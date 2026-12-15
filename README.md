# A Quantile Formula for Shannon Common Entropy in Random Triangle Models

[Kocaoglu et al., NeurIPS 2020, Conjecture 1, §3 p. 6](https://proceedings.neurips.cc/paper_files/paper/2020/file/cae7115f44837c806c9b23ed00a1a28a-Paper.pdf#page=6) asks for a positive fraction of the smaller marginal entropy under the uniform generative model. There is no uniform positive fraction over arbitrary priors and latent alphabets. The full preprint gives a uniform first-order quantile formula, characterizes both endpoint regimes, and proves the high-confidence positive result for fixed latent support or bounded latent entropy, including the paper's one-bit experimental envelope.

[Full PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Short counterexample](paper/counterexample.pdf)

Two Lean 4 modules check 18 declarations for finite packing and rounding, entropy meshes, scalar Laplace and entropy bounds, and product decomposition. The continuous random model and asymptotic theorems are paper proofs. Independent exact rational scripts check finite identities, not the asymptotics.

```sh
python3 -I verification/exact.py
python3 -I verification/exact_layers.py
cd lean
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true TriangleEntropy.lean
lake env lean -j1 -DwarningAsError=true CommonEntropyLayers.lean
```

AI assistance was used for exploration, drafting and verification. Internal review does not constitute external peer review.
