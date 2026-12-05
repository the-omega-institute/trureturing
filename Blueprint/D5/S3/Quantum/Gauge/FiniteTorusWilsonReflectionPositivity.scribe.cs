using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class FiniteTorusWilsonReflectionPositivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.";
    private static LibraryNoteRef Reflection => LibraryNoteRef.Create("D5/L/LieTheory/jaffejanssens2017reflection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conjugate symmetry, constant-weight factorization, reflection positivity, "
        + "and Cauchy–Schwarz for the finite Wilson pairing.",
        H("Wilson reflection positivity on a finite spatial torus"),
        Blocks(
            Paragraph(Text(
                "For a real kernel K on two copies of a finite set X, the reflection pairing of f and g "
                + "is Σₓ Σᵧ K(x,y) overline(f(y)) g(x). Reflection exchanges the copies and conjugates "
                + "the value of the first observable.")),
            Paragraph(Text(
                "For every real weight w on X, the pairing of f with itself for K(x,y) = w(x)w(y) equals "
                + "the squared norm of Σₓ w(x) f(x), regarded as a complex number.")),
            Paragraph(Text(
                "For finitely many complex features Aᵢ and real coefficients cᵢ, put "
                + "V(x,y) = Σᵢ cᵢ Re(Aᵢ(x) overline(Aᵢ(y))). When the coefficients are nonnegative, "
                + "the coordinates B are the real and imaginary parts of Aᵢ scaled by √cᵢ, so V(x,y) is "
                + "their dot product. For each natural n, expanding V(x,y)ⁿ gives one product "
                + "∏ₖ Bₚ₍ₖ₎(x) Bₚ₍ₖ₎(y) for each length-n word p in the coordinate indices. "
                + "Summing each term over x and y in the diagonal pairing gives the squared "
                + "modulus |Σₓ w(x) f(x) ∏ₖ Bₚ₍ₖ₎(x)|². Thus the pairing for "
                + "w(x)w(y)V(x,y)ⁿ is the sum of these squared moduli. Its real part is "
                + "nonnegative and its imaginary part is zero for every real w and complex f. "
                + "At n = 0 the empty word gives the unperturbed product pairing, including "
                + "when the feature set is empty.")),
            Node("exponential-reflection-positivity", "exponential_boltzmann_reflection_positivity",
                "Exponential reflection positivity",
                "For every real half action S and real β, assume βcᵢ ≥ 0 for each feature. "
                + "The diagonal pairing with weight w(x)w(y) exp(β(S(x) + S(y) + V(x,y))) is real "
                + "and nonnegative. The real and imaginary features scaled by √(βcᵢ) have dot "
                + "product βV(x,y). FiniteGaussianSchoenberg.entrywise_exp_posSemidef gives "
                + "positive semidefiniteness of the real matrix with entries exp(βV(x,y)), and "
                + "FiniteGaussianSchoenberg.ofReal_posSemidef extends it to complex coefficients. "
                + "Evaluate its quadratic form at x ↦ w(x) exp(β S(x)) f(x). Interchanging the "
                + "two summation indices and using symmetry of V gives the reflection pairing "
                + "with its exact counting normalization.", Reflection),
            Node("sharp-coupling-range", "exponential_boltzmann_rp_iff", "The exact coupling range",
                "At fixed β, the diagonal pairing is real and nonnegative for all finite half "
                + "spaces, finite feature families with nonnegative coefficients, real weights "
                + "and half actions, and complex observables, exactly when β ≥ 0. On two points "
                + "take f(false) = −1 and f(true) = 1. Use f as the single feature with coefficient "
                + "one, unit weights and zero half action. The pairing is the real number 4 sinh β, "
                + "which is strictly negative for every β < 0."),
            Paragraph(Text(
                "The Wilson lattice has two open time halves of length T. Positive T supplies a "
                + "time-zero site on each half for the endpoints of every crossing link. Each time "
                + "slice is the three-dimensional torus (ZMod L)³. Positive L makes ZMod L finite "
                + "with L elements, while ZMod 0 is the integers. A finite gauge group G then makes "
                + "the full and half configuration spaces finite. The group operations supply the "
                + "identity link field and the products and inverses in gauge transformations and holonomies. "
                + "A local gauge sends an oriented link U from v to w to g(v) U g(w)⁻¹. Each plaquette "
                + "contributes the real trace of the represented holonomy. The full pairing divides the "
                + "weighted counting sum by the strictly positive full Wilson partition function Z. "
                + "Each weight is positive for every real β, and the identity link field gives a summand. "
                + "After fixing the crossing links, the half-configuration sum is multiplied by |G|^(L³)/Z.")),
            Paragraph(Text(
                "Local transformations conjugate each plaquette holonomy at its starting site. "
                + "Cyclicity preserves the trace, and summing the individual real traces preserves "
                + "the Wilson action on spatial, internal time-space and crossing plaquettes. "
                + "Orient each crossing link from the negative to the positive half. The gauge "
                + "that is one on the negative half and U₀(x) above x on the positive half sends "
                + "U₀(x) to one and applies a bijection to the half configurations.")),
            Node("temporal-gauge-fixing", "temporal_gauge_fixing", "Counting in temporal gauge",
                "Fix a crossing field c. For any summand into an additive commutative monoid, "
                + "assume it is invariant on that fiber under the temporal gauge determined by c. "
                + "The monoid supplies finite sums invariant under reindexing. "
                + "The sum over the two half fields at c equals their sum with unit crossing links "
                + "by the half-field bijection. When this premise holds on each fiber, the full "
                + "sum is |G|^(L³) copies of the unit-cut sum. Invariance under all site gauges "
                + "implies the premise on every fiber. An indicator in ℕ that a single crossing "
                + "link is one gives a strict counterexample to the unrestricted counting formula "
                + "for any nontrivial finite G. "
                + "Every fixed-cut term is one, while a crossing field with a nonidentity value "
                + "at the selected link contributes zero for every half configuration."),
            Paragraph(Text(
                "The Wilson weight is gauge-invariant. The fiber identity gives Z = C Z₁, where "
                + "C = |G|^(L³) and Z₁ is the counting sum of that weight with all crossing links "
                + "set to one. The normalized fixed-cut kernel is the unit-cut weight divided "
                + "by Z₁, so its scale is C/Z.")),
            Paragraph(Text(
                "Let Aₐ be the permutation of half configurations induced by extending a cut field "
                + "a constantly in time. Average a half observable f by summing f(Aₐ⁻¹ x) over "
                + "all cut fields and dividing by C = |G|^(L³). Gauging the positive and negative "
                + "halves by a and b sends the crossing field b⁻¹a to one. In the fixed-cut pairing "
                + "of the two averaged observables, reindex the half fields by Aₐ and Aᵦ. For each "
                + "b, the map a ↦ b⁻¹a is a bijection on cut fields. Thus the two sums with total "
                + "prefactor 1/C² give the full counting numerator divided by C. Dividing by Z₁ "
                + "gives the original normalized pairing for arbitrary observables and every "
                + "real β. A gauge-invariant half observable equals its cut average.")),
            Paragraph(Text(
                "When crossing links are one, the crossing plaquette holonomy is U₊ U₋⁻¹ for the "
                + "paired spatial links at the cut. The representation homomorphism preserves the "
                + "product and inverse, and unitarity identifies the represented inverse with the "
                + "adjoint. Thus the real trace is the sum over row and column indices of "
                + "Re(rep(U₊)ₐᵦ overline(rep(U₋)ₐᵦ)). The real and imaginary parts of these "
                + "finitely many entries give the real Gram features at the cut.")),
            Node("wilson-conjugate-symmetry", "lattice_ym_4d_conj_symm",
                "Conjugate symmetry of the Wilson pairing",
                "For every real β and arbitrary positive-half observables F and H, conjugating "
                + "the normalized reflection pairing of H with F gives the pairing of F with H. "
                + "The real fixed-cut kernel is symmetric in its two half configurations. "
                + "Exchange them in the pairing of the two cut averages. Taking H = F "
                + "gives zero imaginary part on the diagonal for every β."),
            Node("wilson-constant-weight-class", "wilsonWeightConstant_iff",
                "When the Wilson weight is constant",
                "The weights are constant on the full configuration space exactly when β = 0 "
                + "or the Wilson action is constant. At β = 0 every weight is one for every "
                + "finite gauge group and every unitary representation, including dimension zero. "
                + "At nonzero β, equality with the weight of the identity field implies equality "
                + "of the actions by injectivity of the real exponential and cancellation of β. "
                + "A constant action gives a common positive weight at every real β."),
            Node("wilson-constant-weight-pairing", "wilsonPairing_of_constant_weight",
                "The normalized pairing for constant weights",
                "Let w be the common weight, C = |G|^(L³) the number of crossing fields, and M "
                + "the number of half configurations. The partition function is C M² w. In the "
                + "numerator the independent half sums give C w times the conjugated sum of F "
                + "times the sum of H. Cancelling the positive common factors gives "
                + "overline(mean(F)) mean(H), where mean divides the half-configuration sum by M. "
                + "This applies to every pair of half observables, in particular at β = 0 for "
                + "every Wilson action in the finite spatial torus model."),
            Node("wilson-constant-weight-diagonal", "wilsonPairing_diagonal_of_constant_weight",
                "The diagonal for constant weights",
                "With constant weights the complex diagonal is the real number |mean(F)|², "
                + "by multiplying the uniform mean of F by its conjugate."),
            Node("wilson-constant-weight-cauchy-schwarz", "wilsonPairing_cauchy_schwarz_eq_of_constant_weight",
                "Cauchy–Schwarz equality for constant weights",
                "For constant weights and arbitrary F and H, the squared norm of the pairing "
                + "equals the product of the real diagonal pairings. The factorization and "
                + "multiplicativity of the complex norm give |mean(F)|² |mean(H)|²."),
            Node("wilson-reflection-positivity", "lattice_ym_4d_reflection_positivity",
                "Reflection positivity of the four-dimensional Wilson action",
                "For β ≥ 0 or constant Wilson action, the Wilson diagonal of every positive-half "
                + "observable F is real and nonnegative. For β ≥ 0 use the fixed-cut kernel on the "
                + "cut average of F, with unit coefficients for the crossing features and constant "
                + "real product weights √(C/Z). For a constant action, the constant-weight "
                + "diagonal equals the squared norm of the uniform mean of F. Conjugate symmetry "
                + "supplies diagonal reality.", Reflection),
            Node("wilson-cauchy-schwarz", "lattice_ym_4d_cauchy_schwarz",
                "Cauchy–Schwarz for the normalized pairing",
                "For β ≥ 0 or constant Wilson action, and any positive-half observables F and H, "
                + "the squared norm of their reflection pairing is bounded by the product of the "
                + "real diagonal pairings of F and H. At nonnegative coupling, the real symmetric "
                + "fixed-cut kernel has nonnegative diagonal pairings, so Cauchy–Schwarz applies to "
                + "the two cut averages. At constant action the constant-weight equality applies."),
            Paragraph(Text(
                "A trivial representation in any dimension N sends every holonomy to the identity "
                + "matrix, so each plaquette contributes the same trace N. At N = 0 every plaquette "
                + "trace is an empty sum for every representation, and the Wilson weight is one. "
                + "Both cases satisfy the constant-action hypothesis at every β.")),
            Paragraph(Text(
                "For uniform sharpness in positive dimension, take T = L = 1 and G = {−1, 1} in its "
                + "one-dimensional unitary sign representation. Each half has three spatial "
                + "loops and zero internal time links. All six spatial plaquettes have identity "
                + "holonomy since the three loops commute. There is one crossing link, whose "
                + "sign cancels in each of the three crossing plaquettes. For spatial link signs "
                + "xⱼ and yⱼ on the two halves, their contributions are xⱼyⱼ. The unnormalized "
                + "weight is exp(6β) ∏ⱼ exp(βxⱼyⱼ), with β multiplying the sum of the real "
                + "traces in the exponent. For each direction the four pairs contribute 2(exp β + exp(−β)). "
                + "The full partition function is 2 exp(6β)[2(exp β + exp(−β))]³, where the "
                + "leading two counts the crossing link values.")),
            Paragraph(Text(
                "Let F read the sign of one positive-half loop. This observable is gauge-invariant, "
                + "since the gauge acts by conjugation on the loop. With reflection exchanging the "
                + "halves and complex conjugation fixing the signs, its diagonal inserts xⱼyⱼ into "
                + "the corresponding directional sum, giving 2(exp β − exp(−β)). Normalization "
                + "cancels the other factors and gives tanh β. The unit diagonal equals one and "
                + "the mixed pairing vanishes by simultaneously reversing the two selected signs. "
                + "For β < 0, the sign diagonal is negative and the pair F, 1 also violates the "
                + "Cauchy–Schwarz inequality. For any N ≥ 1, adding N − 1 trivial summands to the "
                + "sign representation adds N − 1 to each plaquette trace. The common multiplier "
                + "of all weights cancels in the normalized pairing, giving the same obstruction "
                + "in every positive dimension. This Wilson example uses direct counting. "
                + "The Lean coupling biconditional above concerns the abstract finite feature kernels.")),
            new DocumentBlock.Section(H("Winding information in thermal gauge records"), Blocks(
                Paragraph(Text(
                    "In the abelian thermal model of Cao, Zhang and Watanabe, the full edge records of "
                    + "disjoint tubes have the same mutual information as their cycle sums. The uniform flat "
                    + "holonomy contributes a common translation to the two winding sums. An entropy identity "
                    + "expresses the extra correlation using the relative winding shift and zero-winding flux "
                    + "readouts. For four-outcome readers the remaining upper bound reduces to event "
                    + "covariance of those two flux records. At K = 2J, parity-corrected core readings have "
                    + "mutual information one bit for once winding and zero for twice winding. The optimum "
                    + "over all four-outcome readers has those values exactly when event covariance of the "
                    + "zero-winding observations vanishes in the spatial limits. This mixing estimate remains "
                    + "open in the coupled model. At strongly separated couplings a dilute polymer "
                    + "construction gives an explicit domain of local equivalence to a flat binary field.")))))));

    private static DocumentBlock Node(string id, string name, string title, string prose,
        params LibraryNoteRef[] sources) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(sources),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
