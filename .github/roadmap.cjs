const childProcess = require('node:child_process')
const { createInterface } = require('node:readline')

const language = process.env.CHRONO_ROADMAP_LANGUAGE ?? ''

async function run(github, request) {
  const child = childProcess.spawn('chrono-host-release', ['roadmap-client-v1'], {
    stdio: ['pipe', 'pipe', 'inherit'],
    env: { ...process.env, CHRONO_ROADMAP_LANGUAGE: language },
  })
  let failure
  child.on('error', error => { failure = error })
  child.stdin.on('error', error => { failure ??= error })
  const closed = new Promise(resolve => child.once('close', resolve))
  const messages = createInterface({ input: child.stdout, crlfDelay: Infinity })
  const lines = messages[Symbol.asyncIterator]()
  const send = value => new Promise((resolve, reject) => {
    child.stdin.write(JSON.stringify(value) + '\n', error => error ? reject(error) : resolve())
  })
  let terminal
  let rejected
  const references = new Map()
  try {
    await send(request)
    for await (const line of lines) {
      const message = JSON.parse(line)
      if (terminal) throw new Error('Unexpected message after roadmap result')
      if (message.done || message.rejected || message.failed_command) {
        terminal = message
        child.stdin.end()
        continue
      }
      const group = github.rest[message.namespace]
      const method = group[message.method]
      let reply
      try {
        const data = message.paginate
          ? await github.paginate(method, message.params)
          : (await method.call(group, message.params))?.data
        if (message.result_ref) references.set(message.result_ref, data)
        if (message.append_result_to) references.get(message.append_result_to).push(data)
        reply = { data: data ?? null }
        rejected = undefined
      } catch (error) {
        rejected = { error }
        const status = error?.status
        reply = { error: { status: Number.isInteger(status) && status >= 100 && status <= 599 ? status : null } }
      }
      await send(reply)
    }
    child.stdin.end()
    const status = await closed
    if (failure) throw failure
    if (terminal?.rejected && rejected && status === 2) throw rejected.error
    if (terminal?.failed_command && status === 2) {
      throw Object.assign(new Error(terminal.error.message), terminal.error, { pid: child.pid })
    }
    if (!terminal?.done || status !== 0) throw new Error('Roadmap process ended before successful completion')
  } finally {
    messages.close()
    child.stdin.destroy()
    if (child.exitCode === null && child.signalCode === null) child.kill()
    await closed
  }
}

module.exports = async (github, context, plan) =>
  run(github, { operation: 'sync-roadmap', repo: context.repo, plan, event_tag: context.payload.release?.tag_name })
module.exports.releaseIssue = async (github, context) =>
  run(github, { operation: 'sync-release-issue', repo: context.repo, run_id: context.payload.workflow_run.id })
