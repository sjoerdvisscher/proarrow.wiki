A build pipeline has dependencies: compile modules before linking, and produce both the executable and its documentation before packaging. Writing those steps in a `do` block gives them a textual order, even when some steps are independent.

This example describes the connections with `Proarrow.Tools.SMC`, records them as an open hypergraph, and reads the graph back into parallel layers. The resulting program runs real GHC, Haddock, and tar commands. The same graph also supplies the diagrams below. [Programming with monoidal categories](Programming-with-monoidal-categories) introduces the SMC notation.

## A small build

The application has three modules. `Model` supplies some numbers, `View` renders them as a text chart, and `Main` uses both. The pipeline prepares their sources, compiles the application, generates HTML documentation, and packages the executable and documentation into an archive.

The wiring is written once:

```haskell
buildGraph prepare@Objs model@Objs view@Objs main@Objs
           link@Objs document@Objs package@Objs =
  toSMC1 \workspace -> SMC.do
    sources <- HG.prim1 prepare -< workspace
    modelObject <- HG.prim1 model -< sources
    viewObject <- HG.prim1 view -< sources
    app <- HG.prim2 main -< (modelObject, viewObject)
    executable <- HG.prim1 link -< app
    docs <- HG.prim1 document -< sources
    HG.prim2 package -< (executable, docs)
```

Each argument is a morphism for one job. `HG.prim1` and `HG.prim2` embed those jobs as graph boxes with one or two input wires and one output. The `Objs` patterns recover the object constraints from the supplied morphisms. `toSMC1` infers the embedded input and output objects from the surrounding morphism type.

At this stage, binding a result records its connections in the graph. It does not launch a process. Reusing `sources` gives the compile and documentation jobs a shared input. `main` needs both object files, and `package` needs both the executable and documentation. Those wires express the dependencies.

## Two ways to read the graph

The graph can be read back into any suitable target category. In `SVG`, each job becomes a labeled box. In the execution target, each becomes an isolated build action.

Ordinary `copyDiscard` read-back gives the following schedule for this example:

<img src="images/parallel/sequential.svg" alt="The build pipeline read back sequentially: source preparation, Model, View, Main, linking, documentation, and packaging" width="300">

Every job follows the preceding one. Reading the same graph with `layered copyDiscard` exposes the independent work:

<img src="images/parallel/parallel.svg" alt="The layered build: Model, View, and documentation share a parallel stage after source preparation; Main, linking, and packaging follow" width="600">

After source preparation, compiling `Model`, compiling `View`, and generating documentation can run together. Compiling `Main` waits for the two object files, linking waits for `Main`, and packaging waits for the executable and documentation.

The execution code selects between the two read-backs:

```haskell
runSequential = runWith HG.copyDiscard
runParallel   = runWith (HG.layered HG.copyDiscard)
```

`runWith` builds the graph with executable jobs and calls `HG.simplify` with that wiring. The result is an executable morphism. No second pipeline definition supplies the parallel version.

## Where concurrency comes from

The execution target distinguishes composition from tensor. Composition runs one job after another and passes its result onward. Tensor runs its two jobs concurrently, using the `Concurrently` applicative from `async` through `Star`.

The graph read-back chooses which boxes to put in the same tensor. The target gives that tensor its concurrent meaning. Reading into `SVG` draws the same grouping side by side instead.

The jobs communicate through the values on their wires and use separate output directories. This matters: moving arbitrary IO actions into parallel execution can change their behavior when they share hidden state. The example's concurrent tensor and sequential composition rely on independent effects commuting, with scheduling differences ignored when comparing results.

`layered` groups whole stages. In this example, `Main` begins after the parallel stage finishes, including documentation. A dependency-driven task scheduler could start `Main` as soon as its two object files were ready. The layered interpretation demonstrates how graph structure supplies concurrency, while keeping execution as composition and tensor in the target category.

## Measuring the execution

The demo records each job's start and finish with a monotonic clock. Here are measurements from one run of both schedules on the same time scale:

<img src="images/parallel/timeline.svg" alt="Measured start and finish times for all jobs under sequential and layered execution" width="900">

The overlapping bars show which commands ran concurrently. Durations depend on the installed compiler, the host, and its current load. This is a tiny build, so process startup and contention can outweigh the benefit of parallel work. The dependency structure stays the same across runs.

## Try it

With `ghc`, `haddock`, and `tar` on `PATH`, start GHCi from the repository root:

```text
cabal repl test:test
```

Then run:

```haskell
import Examples.Parallel
demo "/tmp/smc-build"
```

The demo prints the measured events, totals, and executable output, and writes `sequential.svg`, `parallel.svg`, and `timeline.svg` into `/tmp/smc-build`.

The full implementation is [Examples/Parallel.hs](https://github.com/sjoerdvisscher/proarrow/blob/main/proarrow/test/Examples/Parallel.hs).

[A clocked digital circuit](A-clocked-digital-circuit) applies the same notation to a counter whose connections can be simulated, drawn, and emitted as Verilog.
