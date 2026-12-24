# Two contracts that share a proved library

`gate` and `till` import `libs/limits`, whose `remaining` function is proved in Rattle. `beacon` uses no library.

```sh
barchan workspace test           # build what changed, and run every test
barchan workspace lock           # after a change to libs/, then commit barchan.lock
./ci.sh                          # what CI runs
```

[Share a library between projects](https://github.com/Envy-Life/barchan/blob/main/docs/workspaces.md) explains the files. Copy this directory to start a workspace of your own.
