test -f Meta/analysis-cache-keys/mise.toml
mise -C Meta/analysis-cache-keys exec http:chrono-cache http:trureturing-dependency-cache -- /usr/bin/env -C "$GITHUB_WORKSPACE" trureturing-dependency-cache keys --repository "$GITHUB_WORKSPACE" --with-project
