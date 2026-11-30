using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.NoncommutingQubit;

internal sealed class PetzFeedbackAffinityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pauli Z minimizes the measured affinity of two opposite affine qubit biases. A common finite feedback policy propagates the affinity bound and its quantitative slack to the full prefix law.",
        H("Feedback affinity for affine qubits"),
        Blocks(
            Paragraph(Text(
                "For s²+b²≤1, the state at bias b is (I+sX+bZ)/2. The two outcome masses are evaluated on the same finite POVM, "
                + "or on the same prefix-dependent POVM in a feedback protocol. Write r=√(1−b²). The single-round affinity is at least r, "
                + "and the bound on a prefix of length n is rⁿ.")),
            Result("prefix-mass-probability", "prefixMass_probability", "Prefix probabilities",
                "If every setting gives nonnegative masses summing to one at a parameter, then the prefix at each depth has that same property. The extension equivalence enumerates every prefix and conditional outcome exactly once.",
                DescribeRole.Lemma),
            Result("prefix-bhattacharyya-succ", "prefix_bhattacharyya_succ", "Conditional affinity recursion",
                "For each history at depth n, multiply the geometric mean of its two masses by the conditional affinity of the selected setting. The sum of these products is the affinity at depth n+1. Local masses only need to be nonnegative. The geometric-mean factor vanishes if either history mass is zero. Outcome types may depend on the choice."),
            Result("pow-le-prefix-bhattacharyya", "pow_le_prefix_bhattacharyya", "Iterated affinity lower bound",
                "A nonnegative lower bound f on every setting's conditional affinity gives fⁿ as a lower bound on the prefix affinity at depth n. The induction starts from the unique empty prefix of unit mass."),
            Result("prefix-overlap-ge-of-affinity", "prefixOverlap_ge_of_affinity", "Prefix overlap",
                "For two arbitrary parameters with normalized nonnegative laws, if every setting's affinity is at least f with 0≤f≤1, the sum of the smaller history masses at depth n is at least 1−√(1−f²ⁿ). The proof uses the finite total variation and affinity inequality for the actual prefix laws."),
            Result("worst-sign-fisher-le-of-affinity", "worstSignFisher_le_of_affinity", "Two-sign Fisher bound from affinity",
                "At opposite parameters with regular laws, suppose every setting has individual Fisher caps Q and a two-sign average cap C, with C≤Q. For a uniform affinity floor 0≤f≤1, the lesser transcript information through n rounds is at most nQ minus (Q−C) times the sum of 1−√(1−f²ⁱ) over i from zero through n−1."),
            Result("affine-le-sqrt-of-disk", "affine_le_sqrt_of_disk", "Affine support on the disk",
                "Under s²+b²≤1, b²<1, and x²+z²≤1, the square root of (1+sx)²−b²z² is at least r+sx/r. For a nonnegative affine term compare squares. A negative affine term is bounded by the nonnegative square root.",
                DescribeRole.Lemma),
            Result("affine-sqrt-gap-ge-of-disk", "affine_sqrt_gap_ge_of_disk", "Quantitative disk gap",
                "On the same disks with b²<1, the gap above r+sx/r is at least (b²/4)·[(1−x²−z²)+(1−s²/r²)x²]. The square difference factors into the gap and a sum bounded above by four."),
            Result("weighted-affinity-ge", "weighted_affinity_ge", "Centered weighted affinity",
                "For s²+b²≤1 and disk coordinates with nonnegative weights summing to one and weighted x-coordinate zero, the weighted geometric-mean factors sum to at least r. The proof at b²=1 uses nonnegativity directly."),
            Result("affine-qubit-state-physical", "affineQubitState_physical", "Physical affine state",
                "If s²+b²≤1, the affine qubit matrix is positive semidefinite and has trace one.",
                DescribeRole.Lemma),
            Result("born-mass-probability", "bornMass_probability", "Normalized single-round masses",
                "For a finite POVM and a physical affine state, each real Born mass is nonnegative and their sum is one.",
                DescribeRole.Lemma),
            Result("effect-weight-nonneg", "effectWeight_nonneg", "Positive effect weights",
                "For a positive semidefinite qubit effect, half the real trace is nonnegative.",
                DescribeRole.Lemma),
            Result("effect-disk", "effect_disk", "Disk of a positive effect",
                "For a positive semidefinite qubit effect the normalized real X and Z coordinates obey x²+z²≤1. Division at zero trace gives zero coordinates.",
                DescribeRole.Lemma),
            Result("born-mass-coordinates", "bornMass_coordinates", "Born coordinates",
                "The mass of an outcome at any real s and b is w(1+sx+bz), including when w=0. Half the real trace gives w, and the two normalized coordinates come from the real off-diagonal entry and the difference of diagonal entries.",
                DescribeRole.Lemma),
            Result("sum-effect-weight", "sum_effectWeight", "Total weight",
                "POVM completeness gives a total effect weight of one.",
                DescribeRole.Lemma),
            Result("sum-weighted-effect-x", "sum_weighted_effectX", "Centered transverse coordinate",
                "POVM completeness gives a weighted sum of the X coordinates equal to zero.",
                DescribeRole.Lemma),
            Result("born-mass-geometric-mean", "bornMass_geometric_mean", "Geometric mean of Born masses",
                "For the same POVM effect at opposite biases, the square root of the product of the two Born masses is w times the square root of (1+sx)²−b²z².",
                DescribeRole.Lemma),
            Result("born-mass-geometric-mean-ge", "bornMass_geometric_mean_ge", "Outcome affinity lower bound",
                "With s²+b²≤1 and b²<1, the geometric-mean contribution of an outcome is at least w(r+sx/r). This also holds at zero weight.",
                DescribeRole.Lemma),
            Result("born-bhattacharyya-ge", "born_bhattacharyya_ge", "Minimum physical affinity",
                "For any finite POVM on the physical pair (I+sX±bZ)/2, the measured affinity is at least r."),
            Result("born-bhattacharyya-gap-ge", "born_bhattacharyya_gap_ge", "Physical affinity gap",
                "If s²+b²≤1 and b²<1, the single-round affinity minus r is at least b²/4 times the sum of the disk and transverse-coordinate slack weighted by the effect weights."),
            Result("z-povm-bhattacharyya", "zPOVM_bhattacharyya", "Attainment by Pauli Z",
                "For real s and b, the affinity expression for the computational-basis POVM equals √(1−b²). In the physical range, this attains the lower bound."),
            Result("born-bhattacharyya-eq-iff-z-coordinates", "born_bhattacharyya_eq_iff_z_coordinates", "Equality in effect coordinates",
                "If s²+b²<1 and b is nonzero, the affinity equals r exactly when every positive-weight effect has x=0 and z²=1."),
            Result("born-bhattacharyya-eq-iff-z-support", "born_bhattacharyya_eq_iff_z_support", "Equality as a measurement refinement",
                "Under the same strict assumptions, the minimizing POVMs are exactly those whose effects are nonnegative multiples of either computational-basis projector. The condition includes zero effects."),
            Result("affine-born-law-probability", "affineBornLaw_probability", "Affine Born curve",
                "For each available setting, the probabilities at t are its actual finite Born masses at b=at. They are nonnegative and normalized whenever s²+(at)²≤1.",
                DescribeRole.Lemma),
            Result("prefix-bhattacharyya-affine-gap-ge", "prefix_bhattacharyya_affine_gap_ge", "Accumulated physical affinity gap",
                "Set b=aθ, assume s²+b²≤1 and b²<1, and evaluate the affine Born curve at θ and −θ. The depth-n affinity minus rⁿ is at least b²/4 times the sum of the local POVM defects. At depth k<n each defect is weighted by the geometric mean of its two history masses and by rⁿ⁻¹⁻ᵏ."),
            Result("worst-sign-fisher-affine-le", "worstSignFisher_affine_le", "Fisher bound for affine qubit feedback",
                "For the actual affine Born curve at opposite parameters θ and −θ with s²+(aθ)²≤1, assume regularity at both signs, individual Fisher caps Q, and an average cap C≤Q for every setting. The smaller n-round Fisher information is at most nQ minus (Q−C) times the sum of 1−√(1−(1−(aθ)²)ⁱ) over i from zero through n−1."))));

    private static DocumentBlock.Describe Result(
        string id, string declaration, string title, string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))),
            role);
}
