using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp closed coordinate tails at fixed fourth moment",
        H("Sharp closed coordinate tails at fixed fourth moment"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-tail-sharp-closed-tail"),
                DeclarationHandle.Create(Owner + "sharp_closed_tail"),
                H("The closed threshold bound and its attaining spherical laws"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(
                    Paragraph(Text(
                        "Fix a coordinate i in positive dimension d and a real threshold 0 < t ≤ 1. " +
                        "Let μ be a Borel probability measure on real d-tuples, with squared coordinate sum one " +
                        "almost surely and invariant under every coordinate permutation. Write c = d Eμ[Xᵢ⁴]. " +
                        "Its possible values are exactly [1/d, 1]. For each c in that interval the greatest " +
                        "probability of the closed event Xᵢ² ≥ t is r/d, where r is given by any applicable " +
                        "branch below. A mixture of at most two finite signed-permutation orbit laws on the unit " +
                        "sphere attains the value at the specified c. Each coordinate sign flip preserves this mixture. " +
                        "In dimension one, c = r = 1 and the signed orbit of 1 attains tail one.")),
                    Paragraph(Text(
                        "Let K be the largest natural j ≤ d with jt ≤ 1, and put " +
                        "U = (1 − (K − 1)t)² + (K − 1)t². For t > 1/d put " +
                        "Lⱼ = jt² + (1 − jt)²/(d − j) for 0 ≤ j ≤ K. For each j < K and " +
                        "c in [Lⱼ, Lⱼ₊₁], the optimal expected count r is " +
                        "j + (c − Lⱼ)/(Lⱼ₊₁ − Lⱼ). Let m = Lₖ with k = K if t > 1/d and m = 1/d otherwise. " +
                        "For c in [m, U] the count is K. For c in [U, 1] it is " +
                        "1 + (1 − c)/(2t − Kt²). The formulas agree at shared endpoints.")),
                    Paragraph(Text(
                        "For a squared-coordinate profile y on the simplex, let q = ∑ⱼ yⱼ² and let k count " +
                        "the coordinates with yⱼ ≥ t. In the initial regime, centering at t and applying " +
                        "finite Cauchy–Schwarz on the uncounted coordinates gives q ≥ Lₖ. The secant between " +
                        "successive lower energies bounds the count from above at every integer k. For the " +
                        "last segment, subtract t on the counted coordinates. The residual mass bounds its " +
                        "own squared sum and gives q ≤ (1 − (k − 1)t)² + (k − 1)t² when k ≥ 1. " +
                        "The resulting slope at K gives a count majorant for every k, including zero.")),
                    Paragraph(Text(
                        "Integrating the pointwise affine bounds uses Eμ[q] = d Eμ[Xᵢ⁴] and " +
                        "Eμ[k] = d μ{Xᵢ² ≥ t}. These identities follow by permutation invariance, finite summation " +
                        "and integration of the indicators of the Borel threshold events. At Lⱼ use j copies of t " +
                        "and d − j copies of (1 − jt)/(d − j). At U use one coordinate 1 − (K − 1)t, " +
                        "K − 1 copies of t, and zeros. When t ≤ 1/d the plateau starts at the uniform profile. " +
                        "The axis profile supplies c = 1. Taking square roots, averaging over signed permutations " +
                        "and mixing the two profiles of the applicable segment realizes the prescribed c and tail.")),
                    Paragraph(Text(
                        "In Quantum Geometry §12.4, d = 3 and E[Xᵢ⁴] = 1/5 give c = 3/5. At t = 1/2, " +
                        "K = 2 and U = 1/2, so the sharp tail is 3/5. The mixture uses weight 4/5 on the orbit " +
                        "of the squared profile (1/2, 1/2, 0) and weight 1/5 on the axis orbit. Both coordinates " +
                        "at 1/2 count. The corresponding second- and fourth-moment Markov bounds are 2/3 and 4/5. " +
                        "For two distinct coordinates and a law with individual sign-flip symmetry, " +
                        "SphericalFourthDefect.fourth_moment_correction converts the axis–bisector difference Δ " +
                        "to c = 3/(d + 2) + 2d(d − 1)Δ/(d + 2).")),
                    Paragraph(Text(
                        "The Library reference gives the general prescribed-moment optimization framework in §2. " +
                        "The proof uses Mathlib's sq_sum_le_card_mul_sum_sq and " +
                        "Finset.sum_sq_le_sq_sum_of_nonneg for the finite squared-sum estimates."))),
                DescribeRole.Theorem))));
}
