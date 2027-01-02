# Kit: a complete search of `StartServer`

**Kit is not yet proved.** This is a complete search of the states of its HTTP server, for one driver. It is not a Lean theorem: the Lean kernel does not check it, as its check ran out of memory (15 GB) for a smaller program of 6,311 states. Two questions are open ([#1602](https://github.com/kitproj/go2lean/issues/1602)): is a driver enough, and what to do about the panic below.

```sh
make kit-search                              # all five programs
go run ./scripts/kit-search.go quiet         # one of them (build lean/ first, with Go 1.26 or newer)
```

It runs every night, and fails if a result or a number of states is not the one in [expected.txt](expected.txt). go2lean is the commit that you run it from.

## What it searches

- **The code:** `StartServer` in `internal/server.go` of [Kit](https://github.com/kitproj/kit) at `97fa6a41484af543c762c531be68156dc3b63a9c`, with `dag.go`, `task_node.go`, `index.html` and the packages that they import. The rest of package `internal`, which runs the tasks, does not translate yet and is not there.
- **The driver:** [driver.go.txt](driver.go.txt), which Kit does not have. It does what `Run` does around the server: **one node, one event**, a cancel, and a wait. The four handlers of the server are in the model.
- **The search:** each state that the model can reach. It has no limit on the depth and takes no samples. A second search looks for a data race that the `default` case of a `select` hides.

## Results

| Program | States | Data race | `WaitGroup` misuse | Deadlock | Panic |
|---|---|---|---|---|---|
| `asis`: Kit as it is | 90,331 | no | **yes** | no | **yes** |
| `add`: with `wg.Add(1)` before the `go` statement | 56,573 | no | no | no | **yes** |
| `quiet`: and with a log line in place of the panic | 47,856 | no | no | no | no |
| `nolock`: and with a write of the node with no lock | 47,053 | **yes** | no | no | no |
| `nomarshal`: as `quiet`, with no `MarshalJSON`, so with reads with no lock | 45,842 | **yes** | no | no | no |

The last two have a defect put in, to show that the search finds it.

None of the five can run forever: their states have no cycle. That is about the model of the server, where a run has at most one read by one handler, and not about a real server, which gets requests until it stops.

The two findings in Kit as it is:

- **`WaitGroup` misuse.** `StartServer` calls `wg.Add(1)`, and `Run` starts it with `go`. So `wg.Wait()` in `Run` can come first, and the program can end before the server stops.
- **Panic.** `StartServer` panics on purpose when it cannot listen on the port.

## What it does not say

- Nothing about more nodes or more events than the driver has, or about another caller.
- Nothing about the code of Kit that runs the tasks.
- It trusts the translation and the model of `net/http` (see [Concurrency](../../docs/subset.md#concurrency) and [trust.md](../../docs/trust.md)), and the compiled Lean code that searches.
