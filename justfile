_default:
    @just --list

# Build the AsMath VSIX and install it in VS Code.
vscode:
    @test -x node_modules/.bin/vsce || npm ci
    npm run package --workspace vscode-asmath
    code --install-extension packages/vscode-asmath/asmath.vsix --force
