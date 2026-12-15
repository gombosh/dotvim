# dotvim: Neovim configuration (Lua)

My Neovim setup, written in Lua and managed with [lazy.nvim](https://github.com/folke/lazy.nvim).
It started out as a Vimscript/GVim `vimrc`. The last Vimscript version is kept on the
`vim-legacy` branch.

## Requirements

- **Neovim 0.10 or later.** The F2 comment mappings use Neovim's built-in `gc` commenting,
  which was added in 0.10.
- `git`, because lazy.nvim and the plugins are cloned on first start.
- Optional: `ripgrep` and `fd` for fzf-lua. Mason installs both on first start if they are
  missing. On Ubuntu/Debian the config uses `fdfind` when that is the installed name.
- Optional: The Silver Searcher (`ag`) for the `<F9>` search, and a GitHub Copilot
  subscription for `copilot.vim`.

## Installation (Linux)

```bash
# 1. Back up any existing config
mv ~/.config/nvim ~/.config/nvim.bak

# 2. Install Neovim 0.10+ (Ubuntu example, using the stable PPA)
sudo add-apt-repository ppa:neovim-ppa/stable
sudo apt update
sudo apt install neovim ripgrep fd-find

# 3. Clone this repo as the Neovim config
git clone https://github.com/gombosh/dotvim.git ~/.config/nvim

# 4. Start Neovim. lazy.nvim installs itself and every plugin.
nvim
```

## Layout

```
init.lua                 entry point: options, plugins, keymaps, autocmds, then ~/myvimrc
lua/config/options.lua   editor options, backup/swap/undo dirs, colorscheme (torte)
lua/config/lazy.lua      lazy.nvim bootstrap, with automatic plugin update checks
lua/config/keymaps.lua   key mappings
lua/config/autocmds.lua  autocommands and new-file header templates
lua/config/utils.lua     visual-selection search and the $WS workspace helper
lua/plugins/init.lua     the plugin list and per-plugin settings
.github/workflows/       CI: installs Neovim, runs a headless Lazy sync and a clean start
```

## Plugins

- **Search:** fzf, fzf-lua, vim-grepper, asyncrun.vim
- **Files:** NERDTree, mru.nvim, vim-fetch (opens `file:line`), vim-dirdiff
- **Git:** vim-fugitive, vim-signify, vcscommand.vim
- **Editing:** nvim-autopairs, vim-easy-align, indent-blankline.nvim
- **Python:** black, impsort.vim, vim-virtualenv (uses `./.venv`)
- **AI:** copilot.vim (turned off for files over 100 KB)
- **Look:** lualine.nvim, nvim-web-devicons, vim-colorschemes, log-highlight.nvim
- **Tools:** mason.nvim (makes sure `ripgrep` and `fd` are installed)

## Key mappings

Leader is `\`.

| Keys | Action |
|---|---|
| `<leader>ff` / `fg` / `fb` / `fh` | fzf-lua files / live grep / buffers / help |
| `<leader>gs` | fzf-lua git status |
| `<F9>` | `ag` search (fzf-lua) |
| `<F10>` / `<S-F10>` | Grepper in the git repo / grep the word under the cursor |
| `<leader>g` | AsyncRun grep in the current file |
| `<F1>` | Recent files (MRU) |
| `<F6>` | Toggle NERDTree |
| `<F2>` / `<S-F2>` | Toggle line comment / block comment |
| `<F12>` / `<F11>` | New tab / close window |
| `<S-Left>` / `<S-Right>` | Previous / next tab |
| `<A-Arrows>` | Move between windows |
| `<C-h/j/k/l>` | Move to a window and maximize it |
| `<C-Up>` / `<C-Down>` | Move the line or selection up / down |
| `*` (visual) | Search for the selected text |
| `ga` (normal), `<Enter>` (visual) | EasyAlign |
| `<S-W>` | Toggle wrap |
| `<leader><CR>` | Clear search highlight |
| `<leader>v` | Vertical split and move into it |
| `<leader>pwd` | Copy the file's full path to the clipboard |
| `<leader>ev` | Open `options.lua` in a new tab |
| `<leader>dos` / `unix` / `dos2unix` | Reopen as DOS / Unix, or strip carriage returns |
| `<leader>cm` | Open Mason |

## Behaviour worth knowing

- **Working directory:** the current directory changes to the folder of the file you're in.
- **Backups, swap and undo are on.** On Linux they go to `.backup/`, `.swp/` and `.undo/`
  in the file's folder if those exist, then `~/.backup/`, `~/.swp/`, `~/.undo/`, then `/tmp`.
- **Indentation:** 3 spaces, tabs expanded.
- **New-file headers:** new `.py` files, and new `.v`, `.sv`, `.svh`, `.c`, `.cpp` and `.h`
  files, get a header block with the file name, user, date and a copyright line. The
  company name in that line is set in `lua/config/autocmds.lua`.
- **`$WS`:** when `WS` isn't set and the path contains `users`, the config walks up the path
  and sets `WS` to the first folder that has a `.params` file.

## Personal overrides

If `~/myvimrc` exists, it is sourced last. It is read as Vimscript.
