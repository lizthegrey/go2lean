# What the headline functions need from the standard library

Made by `scripts/stdlib-demand.sh` from [headlines.tsv](headlines.tsv), with go2lean at 9a3bdf1cad13 of 2026-12-31. Don't edit it by hand. It helps to choose the next models of the standard library ([#1646](https://github.com/kitproj/go2lean/issues/1646)).

- A **headline function** is a function that the headline theorems of a popular library are about. For a row with the status `guess`, nobody has written the theorems yet, and the function is only the likely main entry point.
- A **gap** is a function or a type of the standard library that the headline function reaches and that has no model.
- **Other blockers** are the different messages of `needs` about anything else that stops the function: constructs that the translator refuses, and types of other modules. A message can name a variable, so one construct can give several.

Of the 34 headline functions, 14 have no blocker, 9 have only blockers outside the standard library, 11 have both, and **0 have only gaps of the standard library**: these are the ones that a new model alone would free.

## The gaps, in order

By the MVP functions that they block, then the GA functions, then the modules of the survey. The closest function is the blocked one with the fewest other things to do: its other gaps, and its other blockers. The survey is [needs-survey.sh](../../scripts/needs-survey.sh): all the code of its 25 modules, and not only the headline functions.

| Gap | MVP functions | GA functions | Closest function (other gaps, other blockers) | Survey: modules | Survey: places |
|---|---:|---:|---|---:|---:|
| `reflect.StructField` | 4 | 1 | github.com/kelseyhightower/envconfig `Process` (4, 40) | 6 | 14 |
| `context.Context` | 3 | 2 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 6 | 34 |
| `encoding.TextUnmarshaler.UnmarshalText` | 3 | 2 | github.com/kelseyhightower/envconfig `Process` (4, 40) | 6 | 10 |
| `encoding.TextUnmarshaler` | 2 | 1 | github.com/kelseyhightower/envconfig `Process` (4, 40) | 3 | 10 |
| `sync.Pool` | 1 | 2 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 3 | 11 |
| `sync.Pool.Put` | 1 | 2 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 3 | 9 |
| `sync.Pool.Get` | 1 | 2 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 3 | 7 |
| `net/http.Request` | 1 | 1 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 3 | 90 |
| `context.Background` | 1 | 1 | github.com/spf13/cobra `Command.Execute` (3, 123) | 3 | 4 |
| `net/http.Handler` | 1 | 1 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 117 |
| `net/http.ResponseWriter` | 1 | 1 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 66 |
| `net/http.Handler.ServeHTTP` | 1 | 1 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 50 |
| `net/http.Request.WithContext` | 1 | 1 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 11 |
| `time.ParseInLocation` | 1 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 2 |
| `encoding/json.Encoder` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 3 | 5 |
| `encoding/json.Encoder.Encode` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 3 | 5 |
| `encoding/json.Encoder.SetIndent` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 3 | 5 |
| `encoding/json.NewEncoder` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 3 | 5 |
| `context.WithValue` | 1 | 0 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 3 | 4 |
| `runtime.Func.Name` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 3 | 3 |
| `net/http.ResponseWriter.WriteHeader` | 1 | 0 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 14 |
| `net/http.Header.Set` | 1 | 0 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 2 | 9 |
| `encoding/json.Number` | 1 | 0 | github.com/mitchellh/mapstructure `Decode` (3, 70) | 2 | 4 |
| `fmt.Sprintln` | 1 | 0 | github.com/spf13/cobra `Command.Execute` (3, 123) | 2 | 3 |
| `encoding/json.Encoder.SetEscapeHTML` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 2 | 2 |
| `encoding/json.Number.Float64` | 1 | 0 | github.com/mitchellh/mapstructure `Decode` (3, 70) | 2 | 2 |
| `encoding/json.Number.Int64` | 1 | 0 | github.com/mitchellh/mapstructure `Decode` (3, 70) | 2 | 2 |
| `io.StringWriter` | 1 | 0 | github.com/spf13/cobra `Command.Execute` (3, 123) | 1 | 21 |
| `runtime.Frame` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 1 | 11 |
| `runtime.Frames.Next` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 1 | 3 |
| `encoding.BinaryUnmarshaler` | 1 | 0 | github.com/kelseyhightower/envconfig `Process` (4, 40) | 1 | 2 |
| `encoding.BinaryUnmarshaler.UnmarshalBinary` | 1 | 0 | github.com/kelseyhightower/envconfig `Process` (4, 40) | 1 | 1 |
| `fmt.Stringer` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 1 | 1 |
| `net/http.NotFoundHandler` | 1 | 0 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 1 | 1 |
| `net/http.RedirectHandler` | 1 | 0 | github.com/gorilla/mux `Router.ServeHTTP` (10, 10) | 1 | 1 |
| `runtime.CallersFrames` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 1 | 1 |
| `runtime.Frames` | 1 | 0 | github.com/sirupsen/logrus `Logger.Log` (14, 83) | 1 | 1 |
| `flag.Value` | 0 | 2 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 2 | 5 |
| `flag.FlagSet.Parse` | 0 | 2 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 2 | 4 |
| `encoding/json.Unmarshal` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 7 | 27 |
| `text/template.FuncMap` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 4 | 7 |
| `text/template.Template` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 4 | 7 |
| `text/template.Template.Execute` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 4 | 4 |
| `encoding/json.Marshal` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 3 | 21 |
| `context.Context.Value` | 0 | 1 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 3 | 10 |
| `text/tabwriter.NewWriter` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 3 | 3 |
| `text/tabwriter.Writer` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 3 | 3 |
| `text/tabwriter.Writer.Flush` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 3 | 3 |
| `text/template.Must` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 3 | 3 |
| `flag.FlagSet.Var` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 13 |
| `flag.Value.String` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 13 |
| `encoding/csv.Reader.Read` | 0 | 1 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 2 | 7 |
| `flag.Flag` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 7 |
| `encoding/csv.NewReader` | 0 | 1 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 2 | 5 |
| `text/template.Template.Parse` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 4 |
| `flag.FlagSet.VisitAll` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 2 |
| `fmt.Stringer.String` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 2 | 2 |
| `net/http.HandlerFunc` | 0 | 1 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 1 | 21 |
| `net/http.Request.Context` | 0 | 1 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 1 | 13 |
| `flag.FlagSet.Set` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 12 |
| `net/http.HandlerFunc.ServeHTTP` | 0 | 1 | github.com/go-chi/chi/v5 `Mux.ServeHTTP` (12, 14) | 1 | 5 |
| `flag.FlagSet.Visit` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 4 |
| `flag.FlagSet.String` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 2 |
| `flag.FlagSet.StringVar` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 2 |
| `time.Location` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 2 |
| `flag.FlagSet.Duration` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.DurationVar` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Float64` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Float64Var` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Int` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Int64` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Int64Var` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.IntVar` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.SetOutput` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Uint` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Uint64` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.Uint64Var` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.FlagSet.UintVar` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `flag.Value.Set` | 0 | 1 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 1 | 1 |
| `flag.VisitAll` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `io/fs.FileInfo.ModTime` | 0 | 1 | github.com/urfave/cli/v2 `App.Run` (39, 228) | 1 | 1 |
| `sort.StringSlice` | 0 | 1 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 1 | 1 |
| `sort.StringSlice.Sort` | 0 | 1 | github.com/spf13/pflag `FlagSet.Parse` (8, 59) | 1 | 1 |
| `time.FixedZone` | 0 | 1 | github.com/pelletier/go-toml/v2 `Unmarshal` (5, 130) | 1 | 1 |

## The headline functions

"Hidden" means that the function uses something that the model of another package of the module leaves out. `needs` does not say why, so there can be more gaps behind it.

| Library | Function | Bar | Status | Gaps | Other blockers (places) | Hidden |
|---|---|---|---|---:|---:|---|
| github.com/BurntSushi/toml | `Decode` | MVP | guess | 4 | 294 (801) |  |
| github.com/Masterminds/semver/v3 | `NewVersion` | MVP | proved | 0 | 0 (0) |  |
| github.com/Masterminds/semver/v3 | `Version.Compare` | MVP | proved | 0 | 0 (0) |  |
| github.com/armon/go-radix | `Tree.Insert` | GA | guess | 0 | 7 (12) |  |
| github.com/blang/semver/v4 | `Parse` | MVP | proved | 0 | 0 (0) |  |
| github.com/blang/semver/v4 | `Version.Compare` | MVP | proved | 0 | 0 (0) |  |
| github.com/cespare/xxhash/v2 | `Sum64` | MVP | proved | 0 | 0 (0) |  |
| github.com/dustin/go-humanize | `ParseBytes` | MVP | proved | 0 | 0 (0) |  |
| github.com/emirpasic/gods | `List.Add` | GA | guess | 0 | 2 (2) |  |
| github.com/go-chi/chi/v5 | `Mux.ServeHTTP` | GA | guess | 13 | 14 (26) |  |
| github.com/google/btree | `BTreeG.ReplaceOrInsert` | GA | guess | 0 | 15 (38) |  |
| github.com/google/uuid | `Parse` | MVP | proved | 0 | 0 (0) |  |
| github.com/google/uuid | `UUID.String` | MVP | proved | 0 | 0 (0) |  |
| github.com/gorilla/mux | `Router.ServeHTTP` | MVP | guess | 11 | 10 (22) |  |
| github.com/hashicorp/go-version | `Version.Compare` | MVP | proved | 0 | 0 (0) |  |
| github.com/hashicorp/golang-lru/v2 | `Cache.Add` | MVP | guess | 0 | 2 (3) | yes |
| github.com/hashicorp/golang-lru/v2 | `Cache.Get` | MVP | guess | 0 | 2 (3) | yes |
| github.com/iancoleman/strcase | `ToSnake` | MVP | proved | 0 | 0 (0) |  |
| github.com/joho/godotenv | `UnmarshalBytes` | MVP | proved | 0 | 0 (0) |  |
| github.com/kelseyhightower/envconfig | `Process` | MVP | guess | 5 | 40 (61) |  |
| github.com/mitchellh/mapstructure | `Decode` | MVP | guess | 4 | 70 (281) |  |
| github.com/oklog/ulid/v2 | `ULID.String` | MVP | proved | 0 | 0 (0) |  |
| github.com/oklog/ulid/v2 | `ULID.UnmarshalText` | MVP | proved | 0 | 0 (0) |  |
| github.com/olekukonko/tablewriter | `Table.Render` | GA | guess | 0 | 112 (830) | yes |
| github.com/pelletier/go-toml/v2 | `Unmarshal` | GA | guess | 6 | 130 (784) | yes |
| github.com/pkg/errors | `Cause` | MVP | guess | 0 | 4 (5) |  |
| github.com/pkg/errors | `Wrap` | MVP | guess | 0 | 4 (5) |  |
| github.com/sirupsen/logrus | `Logger.Log` | MVP | guess | 15 | 83 (149) |  |
| github.com/spf13/cobra | `Command.Execute` | MVP | guess | 4 | 123 (374) |  |
| github.com/spf13/pflag | `FlagSet.Parse` | GA | planned | 9 | 59 (94) |  |
| github.com/tidwall/btree | `Map.Set` | GA | guess | 0 | 30 (97) |  |
| github.com/tidwall/gjson | `ValidBytes` | MVP | proved | 0 | 0 (0) |  |
| github.com/urfave/cli/v2 | `App.Run` | GA | guess | 40 | 228 (561) |  |
| gopkg.in/yaml.v3 | `Unmarshal` | MVP | guess | 2 | 112 (711) |  |

## Limits

- A function with no blocker is not proved. Its proof can still need contracts, or a model that says more: `needs` doesn't tell whether a model is exact enough for a theorem.
- `needs` can stop at an error, so a fix can show a new blocker behind it.
- There are one or two functions for each library, and many are guesses. Read the order as a list of candidates, and not as a measurement.
- Kit is one of the 20 projects of the MVP, and it is not here: it is measured in its own issue ([#928](https://github.com/kitproj/go2lean/issues/928)).
