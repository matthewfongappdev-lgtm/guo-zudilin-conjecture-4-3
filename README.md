# Proof of Conjecture 4.3 of Guo and Zudilin

Note: [PDF](paper/Fong-Guo-Zudilin-4-3.pdf), [LaTeX source](paper/Fong-Guo-Zudilin-4-3.tex). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. No human referee has checked the result.

**Source.** V. J. W. Guo and W. Zudilin, *Dwork-type supercongruences through a creative q-microscope*, J. Combin. Theory Ser. A 178 (2021), [arXiv:2001.02311](https://arxiv.org/abs/2001.02311), Conjecture 4.3 (p. 28).

`P072.main_theorem`: for every n > 1 with n ≡ 1 (mod 4), every r ≥ 1 and d ∈ {1, 2}, the Dwork-type q-congruence of Guo–Zudilin Conjecture 4.3 (a partial q-analogue of Swisher's (H.3)) holds modulo ∏_{j=1}^{r} Φ_{n^j}(q)², exactly as conjectured. Guo ([arXiv:2310.15207](https://arxiv.org/abs/2310.15207), Theorem 1.3) proved it modulo Φ_{n^r}(q) ∏_{j=1}^{r} Φ_{n^j}(q); the new part is the square at the levels j < r. Swisher's (H.3) itself is not settled by this.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P072.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P072.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/guo-zudilin-conjecture-4-3
cd guo-zudilin-conjecture-4-3
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
