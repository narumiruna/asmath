_default:
    @just --list

# Build the Prose VSIX and install it in VS Code.
vscode:
    @test -x node_modules/.bin/vsce || npm ci
    npm run package --workspace vscode-lean-prose
    code --install-extension packages/vscode-lean-prose/lean-prose.vsix --force
