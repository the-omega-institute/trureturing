const { setTimeout: sleep } = require('node:timers/promises')

const releases = {
  'Cache Release Publish': ['cache-release', 'cache-release-publish.yml', ['push', 'schedule', 'workflow_dispatch']],
  'Report Release Publish': ['report-release', 'report-release-publish.yml', ['workflow_run', 'schedule', 'workflow_dispatch']],
  'DAG and truth release': ['truth-release', 'truth-release-publish.yml', ['workflow_run', 'schedule', 'workflow_dispatch']],
}

function transient(error) {
  return [500, 502, 503, 504].includes(error.status) || ['ECONNRESET', 'ETIMEDOUT', 'EAI_AGAIN'].includes(error.code)
}

async function record(github, context, source, recovery) {
  const { owner, repo } = context.repo
  const repository = owner + '/' + repo
  const run = source ? undefined : context.payload.workflow_run
  const name = run ? run.name : context.workflow
  const release = releases[name]
  if (repository !== 'the-omega-institute/trureturing' || !Object.hasOwn(releases, name)) return
  const [environment, file, events] = release
  const path = '.github/workflows/' + file
  if (run) {
    if (run.head_repository?.full_name !== repository || run.head_branch !== 'dev' ||
        run.path !== path || !events.includes(run.event)) return
  } else if (!events.includes(context.eventName) || context.ref !== 'refs/heads/dev' ||
      process.env.GITHUB_REF_PROTECTED !== 'true' ||
      process.env.GITHUB_WORKFLOW_REF !== repository + '/' + path + '@refs/heads/dev') {
    throw new Error('release deployment requires its protected publisher')
  }

  const id = run ? run.id : context.runId
  const attempt = run ? run.run_attempt : Number(process.env.GITHUB_RUN_ATTEMPT)
  if (![id, attempt].every(n => Number.isSafeInteger(n) && n > 0)) throw new Error('invalid release run identity')
  const completionEvent = run && context.payload.action === 'completed'
  if (completionEvent && (run.status !== 'completed' || !run.conclusion)) throw new Error('missing release conclusion')
  const api = github.rest.repos
  const address = { owner, repo, environment, per_page: 100 }
  const created = run ? run.created_at :
    (await github.rest.actions.getWorkflowRun({ owner, repo, run_id: id })).data.created_at
  let deployment, previous
  for await (const { data } of github.paginate.iterator(api.listDeployments, address)) {
    for (const item of data) {
      const identity = item.payload
      if (identity?.workflow_run_id !== id) continue
      if (identity.run_attempt === attempt) {
        if (deployment) throw new Error('duplicate deployment for this release attempt')
        deployment = item
      } else if (Number.isSafeInteger(identity.run_attempt) && identity.run_attempt < attempt &&
          (!previous || identity.run_attempt > previous.payload.run_attempt)) previous = item
    }
    // A deployment cannot predate its parent workflow run.
    if (data.at(-1)?.created_at < created) break
  }
  // Rerun-failed-jobs can skip the successful pin job. Reuse the source it tracked.
  if (completionEvent && !deployment) return
  source ??= deployment?.sha ?? previous?.sha
  if (!source) return
  if (!/^[0-9a-f]{40}$/.test(source) || [deployment, previous].some(row => row && row.sha !== source)) {
    throw new Error('inconsistent release deployment source')
  }
  const log_url = (process.env.GITHUB_SERVER_URL || 'https://github.com') + '/' + repository +
    '/actions/runs/' + id + '/attempts/' + attempt
  if (!deployment) {
    if (run?.event === 'workflow_dispatch' && environment !== 'truth-release' &&
        (run.actor?.login !== 'loning' || run.triggering_actor?.login !== 'loning')) return
    // A lost create response can already have allocated a deployment. Only re-read it.
    if (recovery.uncertain) throw recovery.uncertain
    try {
      deployment = (await api.createDeployment({ owner, repo, ref: source, environment,
        auto_merge: false, required_contexts: [], description: name,
        payload: { workflow_run_id: id, run_attempt: attempt } })).data
    } catch (error) {
      if (transient(error)) recovery.uncertain = error
      throw error
    }
    if (!deployment.id || deployment.sha !== source) throw new Error('unexpected release deployment response')
  }
  const key = { owner, repo, deployment_id: deployment.id }
  const latest = (await api.listDeploymentStatuses({ ...key, per_page: 1 })).data[0]
  // An in_progress event may be delivered after its completed event.
  let conclusion = completionEvent ? run.conclusion : undefined
  if (run && !completionEvent) {
    const actual = (await github.rest.actions.getWorkflowRunAttempt({ owner, repo, run_id: id, attempt_number: attempt })).data
    if (actual.status === 'completed') conclusion = actual.conclusion
  }
  const state = !conclusion ? 'in_progress' : conclusion === 'success' ? 'success' :
    conclusion === 'failure' ? 'failure' : 'error'
  if (latest?.state === state || (!conclusion && ['success', 'failure', 'error', 'inactive'].includes(latest?.state))) return
  await api.createDeploymentStatus({ ...key, state, log_url, auto_inactive: false,
    description: conclusion ? name + ' finished (' + conclusion + ')' : name + ' in progress' })
}

module.exports = async function track(github, context, source) {
  const deadline = Date.now() + 65 * 60_000
  const recovery = {}
  for (let attempt = 0; ; attempt++) {
    try {
      return await record(github, context, source, recovery)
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
