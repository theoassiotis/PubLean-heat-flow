# Mathematical references

The principal paper is T. Assiotis, [On the heat flow conjecture for random
matrices, arXiv:2608.05185v2](https://arxiv.org/abs/2608.05185v2).
The references below concern ingredients used or compared in the
formalisation. Bracketed numbers use the printed PDF bibliography.

| Reference | Source modules or topic |
| --- | --- |
| [1] G. Akemann and G. Vernizzi, *Characteristic polynomials of complex random matrix models*, Nuclear Physics B 660 (2003), 532–556. | [Elliptic eigenvalue law](HeatFlow/EllipticActualEigenvalueLaw.lean), [polynomial second moment](HeatFlow/EllipticActualCharpolyMoment.lean) |
| [4] G. Ben Arous, P. Bourgade and B. McKenna, *Exponential growth of random determinants beyond invariance*, Probability and Mathematical Physics 3 (2022), 731–789. | [Regularised determinant estimates](HeatFlow/DeformedGUEDeterminantLimit.lean) |
| [5] R. Bhatia, *Matrix Analysis*, Springer, 1997. | [Hermitian trace Lipschitz estimates](HeatFlow/HermitianTraceLipschitz.lean) |
| [6] P. Biane, *On the free convolution with a semi-circular distribution*, Indiana University Mathematics Journal 46 (1997), 705–718. | [Boundary law and regularity](HeatFlow/BoundaryDeformedGUE.lean) |
| [7] T. Bloom, *Weighted polynomials and weighted pluripotential theory*, Transactions of the AMS 361 (2009), 2163–2179. | [Weighted Bernstein–Markov bound](HeatFlow/WeightedIntervalBernsteinMarkov.lean) |
| [10] M. Capitaine, C. Donati-Martin, D. Féral and M. Février, *Free convolution with a semicircular distribution and eigenvalues of spiked deformations of Wigner matrices*, Electronic Journal of Probability 16 (2011), 1750–1792. | [Deformed Gaussian spectral law](HeatFlow/DeformedGUESpectralConvergence.lean) |
| [11] B. K. Driver, B. C. Hall and T. Kemp, *The complex-time Segal–Bargmann transform*, Journal of Functional Analysis 278 (2020), 108303. [DOI](https://doi.org/10.1016/j.jfa.2019.108303) | [Polynomial norm transfer](HeatFlow/GaussianPolynomialNormTransfer.lean) |
| [17] B. C. Hall and C.-W. Ho, *The heat flow conjecture for polynomials and random matrices*, Letters in Mathematical Physics 115 (2025), Paper 60. [DOI](https://doi.org/10.1007/s11005-025-01946-9) | [Covariance change for characteristic polynomials](HeatFlow/GaussianMatrixHeatTransferGeneral.lean) |
| [19] B. C. Hall, C.-W. Ho, J. Jalowy and Z. Kabluchko, *Zeros of random polynomials undergoing the heat flow*, Electronic Journal of Probability 30 (2025), Paper 159. [DOI](https://doi.org/10.1214/25-EJP1421) | [Interior ellipse potential](HeatFlow/EllipticLogPotentialInterior.lean) |
| [26] M. Ledoux, *The Concentration of Measure Phenomenon*, AMS, 2001. | [Gaussian concentration](HeatFlow/GaussianLipschitzConcentration.lean) |
| [27] H. N. Mhaskar and E. B. Saff, *The distribution of zeros of asymptotically extremal polynomials*, Journal of Approximation Theory 65 (1991), 279–300. | [Interval zero criterion](HeatFlow/WeightedIntervalZeroConvergence.lean) |
| [30] NIST, [Digital Library of Mathematical Functions, Eq. 18.18.28](https://dlmf.nist.gov/18.18#E28). | [Heat–Hermite Mehler identity](HeatFlow/HeatHermiteMehler.lean) |
| [31] H. H. Nguyen and S. O'Rourke, *The elliptic law*, International Mathematics Research Notices 2015 (2015), 7620–7689. [DOI](https://doi.org/10.1093/imrn/rnu174) | [Elliptic spectral weak limit](HeatFlow/EllipticSpectralWeakLimit.lean) |
| [34] R. Pemantle and Y. Peres, *Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures*, Combinatorics, Probability and Computing 23 (2014), 140–160. [DOI](https://doi.org/10.1017/S0963548313000345) | [Elliptic matrix concentration](HeatFlow/EllipticMatrixConcentration.lean) |
| [35] E. B. Saff, *Logarithmic potential theory with applications to approximation theory*, Surveys in Approximation Theory 5 (2010), 165–200. | [Weighted Bernstein–Walsh bounds](HeatFlow/WeightedBernsteinWalshInterval.lean) |
| [36] R. Speicher, [*Free probability theory*](https://rolandspeicher.com/wp-content/uploads/2025/04/free-probability_v2.pdf), lecture notes, version 2, 2025. | [$R$-transform definition](HeatFlow/Definitions.lean), [existence](HeatFlow/RTransformExistence.lean), [uniqueness](HeatFlow/RTransformUniqueness.lean) |
| [40] D.-V. Vu, [*An introduction to pluripotential theory*](https://www.mi.uni-koeln.de/~vuviet/Vu_lectures.chapter1-3.pdf), lecture notes, 2021. | Hartogs' lemma in the paper. The formalised application uses the [direct local $L^1$ proof](HeatFlow/PlanarLogPotentialLimit.lean). |

The bundled matrix results come from the Lean formalisation associated with T. Assiotis, [Random entire functions from random polynomials with real zeros, arXiv:2202.03362v3](https://arxiv.org/abs/2202.03362v3). See [the Hermitian factorisation interface](HeatFlow/Reuse.lean).
