if [[ -f Meta/analysis-cache-keys/mise.toml ]]; then
  exec mise -C Meta/analysis-cache-keys exec http:chrono-cache http:trureturing-dependency-cache -- /usr/bin/env -C "$GITHUB_WORKSPACE" trureturing-dependency-cache keys --repository "$GITHUB_WORKSPACE" --with-project
fi
exec python3 tools/scripts/worktree/lean_actions.py keys --repository "$GITHUB_WORKSPACE"
