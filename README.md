# Two jumps for a single quadratic trace sequence

Let T₀ = 2, T₁ = 5 and Tₙ₊₂ = 5Tₙ₊₁ − 5Tₙ. The structure expands addition and order on the natural numbers by one unary predicate for the range of nTₙ. Its theory and its uniform compiler have the degree of the second Turing jump. Each individual satisfaction relation is computable. Even under the syntactic promise in Theorem 1.1, the truth problem requires the second jump.

Read the [article](article/quadratic-trace.pdf) or its [TeX source](article/quadratic-trace.tex). The [claim map](article/claims.json) pairs passages with exact Lean declarations and their recorded types. The [full theorem inventory](theorems.json) records the source hashes and 480 public extension statements.

## Reproduction

Start from a clean checkout with Elan and Python 3.11 or newer. The project pins Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Dependencies are obtained using Lake. The mathlib cache step is optional. If it is unavailable, Lake can build the dependencies from source.

```sh
python3 -I -S -B check.py --sources-only
lake exe cache get
python3 -I -S -B check.py
```

The first command verifies the local module closure, normalized source hashes and the vendor manifest offline. The last command also runs `lake build`, invokes [Audit.lean](Audit.lean), compares the resulting declaration names, types and axioms against the inventory, and executes `lake env leanchecker --fresh -v Extensions.Degree`. The axiom audit allows only propositional extensionality, classical choice and quotient soundness. A source comparison alone gives no new kernel check.

For a standard Lake build, `lake build` is sufficient. The default library compiles all 61 extension modules. Its [degree theorem](Extensions/Degree.lean) imports the [closed-sentence reduction](Extensions/Descent.lean) and the upper-bound argument. The remaining 84 local modules comprise 56 FixedQuery and 28 adapted OpenAI modules.

## Origin and scope

The proof sources and inventory come from [the quadratic project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2d32b4669210220ac3ae19d96b29c83b60dff506/research/two-power-degree/lean) in [PR 53](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/53). The [original replay](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2d32b4669210220ac3ae19d96b29c83b60dff506/research/two-power-degree/lean/replay.py) generates two modules from the [decision project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2d32b4669210220ac3ae19d96b29c83b60dff506/research/frontier/decision/lean). Here both [Separated](Extensions/Separated.lean) and [TraceCode](Extensions/TraceCode.lean) are supplied as ordinary Lean source files with the original inventory hashes. This package adds a standalone Lake configuration and a local check script. It does not depend on a sibling checkout.

Willy Nilsson directed the research. Codex developed the Lean extension with mathematical contributions from GPT-6.3 Astra and Claude Fable. The [vendor notes](vendor/README.md) detail the OpenAI family 242 port and its [Apache 2.0 licence](vendor/LICENSE). The source project's December 16, 2026 replay record describes local verification of these proof files. A separate review is needed to assess how the mathematical exposition matches the formal statements.

To rebuild the manuscript, run `latexmk -pdf -halt-on-error quadratic-trace.tex` in `article/` with standard TeX Live packages. The source embeds its bibliography. The accompanying BibTeX file supplies structured references.
