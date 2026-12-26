const { setTimeout: sleep } = require('node:timers/promises')

const releases = {
  'Cache Release Publish': ['cache-release', 'cache-release-publish.yml', ['push', 'schedule', 'workflow_dispatch']],
  'DAG and truth release': ['truth-release', 'truth-release-publish.yml', ['workflow_run', 'schedule', 'workflow_dispatch']],
}
const terminal = new Set(['success', 'failure', 'error', 'inactive'])

function transient(error) {
  return [500, 502, 503, 504].includes(error.status) || ['ECONNRESET', 'ETIMEDOUT', 'EAI_AGAIN'].includes(error.code)
}

async function status(api, context, deployment, latest, conclusion) {
  const { owner, repo } = context.repo
  const { workflow_run_id, run_attempt } = deployment.payload
  const state = !conclusion ? 'in_progress' : conclusion === 'success' ? 'success' :
    conclusion === 'failure' ? 'failure' : 'error'
  if (latest?.state === state || (!conclusion && terminal.has(latest?.state))) return
  const url = (process.env.GITHUB_SERVER_URL || 'https://github.com') + '/' + owner + '/' + repo
  await api.createDeploymentStatus({ owner, repo, deployment_id: deployment.id,
    state, log_url: url + '/actions/runs/' + workflow_run_id + '/attempts/' + run_attempt, auto_inactive: false,
    description: conclusion ? context.workflow + ' finished (' + conclusion + ')' : context.workflow + ' in progress' })
}

async function reconcile(github, context, tracked, current, create) {
  const { owner, repo } = context.repo
  const repository = owner + '/' + repo
  const [, file, events] = releases[context.workflow]
  const api = github.rest.repos
  const entries = [...tracked.values()]
  for (let offset = 0; offset < entries.length; offset += 50) {
    const batch = entries.slice(offset, offset + 50)
    // Read actual reruns and pending statuses in bulk, including reruns of older sources.
    const query = batch.map(({ id, attempts }) => {
      const url = 'https://github.com/' + repository + '/actions/runs/' + id
      const rows = [...attempts.values()].map(d => 'd' + d.id + ':node(id:' + JSON.stringify(d.node_id) +
        '){... on Deployment{latestStatus{state}}}')
      return 'r' + id + ':resource(url:' + JSON.stringify(url) + '){... on WorkflowRun{databaseId runAttempt}} ' + rows.join(' ')
    }).join('\n')
    const snapshot = await github.graphql('{ ' + query + ' }')
    for (const { id, attempts, source } of batch) {
      const run = snapshot['r' + id]
      if (run?.databaseId !== id) continue
      for (let attempt = Math.min(...attempts.keys()); attempt <= run.runAttempt; attempt++) {
        if (id === current.id && attempt === current.attempt) continue
        let deployment = attempts.get(attempt)
        const state = deployment && snapshot['d' + deployment.id]?.latestStatus?.state.toLowerCase()
        if (terminal.has(state)) continue
        const key = { owner, repo, run_id: id, attempt_number: attempt }
        const actual = (await github.rest.actions.getWorkflowRunAttempt(key)).data
        if (actual.id !== id || actual.run_attempt !== attempt || actual.name !== context.workflow ||
            actual.path !== '.github/workflows/' + file || actual.head_branch !== 'dev' ||
            actual.head_repository?.full_name !== repository || !events.includes(actual.event) ||
            actual.status !== 'completed' || !actual.conclusion) continue
        if (!deployment) {
          // Cancelled while queued and superseded pins have no admitted publication work.
          let admitted = false
          for await (const { data } of github.paginate.iterator(github.rest.actions.listJobsForWorkflowRunAttempt,
            { ...key, per_page: 100 })) {
            admitted = data.some(job => job.run_attempt === attempt && job.runner_id > 0 &&
              ((job.name.startsWith('publish / ') && !['publish / pin', 'publish / deployment / status'].includes(job.name)) ||
               (file === 'cache-release-publish.yml' && job.name.startsWith('writer / publish / ')) ||
               ['build', 'publish', 'older-build', 'older-publish'].includes(job.name)))
            if (admitted) break
          }
          if (!admitted) continue
          deployment = await create(id, attempt, source)
        }
        await status(api, context, deployment, { state }, actual.conclusion)
      }
    }
  }
}

async function record(github, context, source, conclusion, recovery) {
  const { owner, repo } = context.repo
  const repository = owner + '/' + repo
  const name = context.workflow
  if (repository !== 'the-omega-institute/trureturing' || !Object.hasOwn(releases, name)) return
  const [environment, file, events] = releases[name]
  const path = '.github/workflows/' + file
  // Historical attempts can still finish under the old event names.
  if ((environment === 'truth-release' && context.eventName !== 'workflow_run') ||
      !events.includes(context.eventName) || context.ref !== 'refs/heads/dev' ||
      process.env.GITHUB_REF_PROTECTED !== 'true' ||
      process.env.GITHUB_WORKFLOW_REF !== repository + '/' + path + '@refs/heads/dev') {
    throw new Error('release deployment requires its protected publisher')
  }
  const id = context.runId
  const attempt = Number(process.env.GITHUB_RUN_ATTEMPT)
  if (![id, attempt].every(n => Number.isSafeInteger(n) && n > 0)) throw new Error('invalid release run identity')
  if (typeof source !== 'string' || !/^[0-9a-f]{40}$/.test(source)) throw new Error('invalid release deployment source')

  const api = github.rest.repos
  const address = { owner, repo, environment, task: 'deploy', per_page: 100 }
  const description = environment === 'cache-release' ? name + ' (writer v2)' : name
  const tracked = new Map()
  for await (const { data } of github.paginate.iterator(api.listDeployments, address)) {
    for (const item of data) {
      const owned = item.creator?.login === 'github-actions[bot]' &&
        (item.description === name || item.description === description)
      const legacy = environment === 'cache-release' && item.creator?.login === 'loning' &&
        item.description === 'Lean 编译缓存发布'
      if (!owned && !legacy) continue
      const identity = item.payload
      if (![identity?.workflow_run_id, identity?.run_attempt].every(n => Number.isSafeInteger(n) && n > 0)) continue
      // Every attempt belongs to its original workflow revision. Keep old runs
      // visible to their own observer when recovering a missing deployment.
      const runDescription = item.description === description ? description : name
      const history = tracked.get(identity.workflow_run_id) || {
        id: identity.workflow_run_id, source: item.sha, description: runDescription, attempts: new Map(),
      }
      if (history.source !== item.sha || history.description !== runDescription || history.attempts.has(identity.run_attempt)) {
        throw new Error('inconsistent release deployment history')
      }
      history.attempts.set(identity.run_attempt, item)
      tracked.set(history.id, history)
    }
  }
  const history = tracked.get(id)
  if (history && history.source !== source) throw new Error('inconsistent release deployment source')
  const create = async (runId, runAttempt, sha) => {
    // A lost create response can already have allocated a deployment. Only re-read it.
    const identity = runId + '/' + runAttempt
    if (recovery.has(identity)) throw recovery.get(identity)
    try {
      const deployment = (await api.createDeployment({ owner, repo, ref: sha, environment,
        auto_merge: false, required_contexts: [], description: tracked.get(runId)?.description || description,
        payload: { workflow_run_id: runId, run_attempt: runAttempt } })).data
      if (!deployment.id || deployment.sha !== sha) throw new Error('unexpected release deployment response')
      return deployment
    } catch (error) {
      if (transient(error)) recovery.set(identity, error)
      throw error
    }
  }
  const deployment = history?.attempts.get(attempt) || await create(id, attempt, source)
  const latest = (await api.listDeploymentStatuses({ owner, repo, deployment_id: deployment.id, per_page: 1 })).data[0]
  await status(api, context, deployment, latest, conclusion)
  if (!conclusion) {
    try {
      await reconcile(github, context, tracked, { id, attempt }, create)
    } catch (error) {
      console.warn('Previous deployment status recovery deferred to the next activation:', error.message)
    }
  }
}

function publicationResult({ pin, build, publish, plan, prepare, coordinate, finish,
  'older-build': olderBuild, 'older-publish': olderPublish }) {
  if (!publish) {
    const jobs = [pin, plan, coordinate, finish]
    if (prepare) jobs.push(prepare)
    if (jobs.some(job => job.result === 'cancelled')) return 'cancelled'
    if (jobs.some(job => !['success', 'skipped'].includes(job.result))) return 'failure'
    return pin.result === 'success' && finish.result === 'success' ? 'success' : 'failure'
  }
  const results = [pin.result, build?.result, publish.result]
  if (olderBuild && pin.outputs?.older) {
    results.push(olderBuild.result, olderPublish.result)
    if (results.includes('cancelled')) return 'cancelled'
    return results.every(result => result === 'success') ? 'success' : 'failure'
  }
  if (results.includes('cancelled')) return 'cancelled'
  if (pin.result !== 'success' || (build && build.result !== 'success')) return 'failure'
  if (publish.result === 'skipped' && build?.outputs?.existing) return 'success'
  return publish.result === 'success' ? 'success' : 'failure'
}

module.exports = async function track(github, context, source, jobs) {
  const conclusion = jobs && publicationResult(jobs)
  const deadline = Date.now() + 65 * 60_000
  const recovery = new Map()
  for (let attempt = 0; ; attempt++) {
    try {
      return await record(github, context, source, conclusion, recovery)
    } catch (error) {
      const headers = error.response?.headers || {}
      const limited = error.status === 429 || (error.status === 403 &&
        (headers['retry-after'] || headers['x-ratelimit-remaining'] === '0' || /rate limit/i.test(error.message)))
      if ((!limited && !transient(error)) || attempt === 3) throw error
      const delay = limited ? Math.max(1, Number(headers['retry-after'] || 60 * 2 ** attempt),
        headers['x-ratelimit-remaining'] === '0' ? Number(headers['x-ratelimit-reset'] || 0) - Date.now() / 1000 + 1 : 0) :
        2 ** attempt
      if (!Number.isFinite(delay) || Date.now() + delay * 1000 >= deadline) throw error
      console.log('Retrying GitHub deployment tracking in ' + Math.ceil(delay) + ' seconds')
      await sleep(delay * 1000)
    }
  }
}
