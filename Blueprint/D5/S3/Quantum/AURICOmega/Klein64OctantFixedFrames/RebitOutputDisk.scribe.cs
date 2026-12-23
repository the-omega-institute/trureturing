using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitOutputDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attainable one-site readout after a normalized-square step.",
        H("A sharp one-rebit output disk"),
        Blocks(
            Describe.Lean(DescribeId.Create("reaches-iff-disk"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk"),
                H("The reachable X and Z components form a closed disk"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/LinearAlgebra/wootters2012entanglementsharing")),
                Blocks(
                    Paragraph(Text(
                        "Take at least two rebits and fix all initial real rank-one product statistics "
                        + "to those of the uniform state. Positive semidefiniteness and those statistics "
                        + "give trace one. Keep the computational diagonal, multiply off-diagonal entries "
                        + "by c, and divide the square by its trace.")),
                    Paragraph(Text(
                        "With m the dimension of one block conditioned on the first bit, the exact "
                        + "radius in the X and Z plane is c²(m−2)/(4+c²(m−2)). The two-rebit case and "
                        + "zero retention both give the origin. The formula holds for all real c. "
                        + "A dephasing mixture uses c between zero and one.")),
                    Paragraph(Text(
                        "Apply the paired purity bound to the two conditional blocks. Squared "
                        + "cross-block entries cancel in the Z numerator and enter the denominator. "
                        + "The bound is attained by one rank-two Wootters block and one uniform block. "
                        + "Their product statistics agree with the uniform state. Mix the attaining "
                        + "state with the uniform state to fill the radii, and conjugate by a real "
                        + "orthogonal matrix on the first site to obtain every direction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-cross-energy-endpoints"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints"),
                H("Exact comparisons for the two sector radii"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a symmetric real frame with two equally sized finite sectors. "
                        + "Write D₀ and D₁ for the two sums of squared diagonal entries, "
                        + "p and q for the respective off-diagonal squared energies, and e "
                        + "for the sum of squares in the upper cross block. Put t = c² and "
                        + "B = D₀+D₁+2te. The exact Z readout is "
                        + "(D₀−D₁+t(p−q))/(B+t(p+q)), using totalized real division. "
                        + "At zero retention it is zero exactly when D₀ = D₁.")),
                    Paragraph(Text(
                        "For K = U−D₀ ≥ 0, put N = tK. The actual and original radii are "
                        + "R = N/(B+N) and R₀ = N/(2D₀+N). Either radius is zero exactly when "
                        + "c = 0 or K = 0. The denominator difference is Δ = D₁−D₀+2te. "
                        + "The comparison R ≤ R₀ holds exactly when N = 0 or Δ ≥ 0. "
                        + "The radii are equal exactly when N = 0 or Δ = 0. "
                        + "Strict inequality R < R₀ holds exactly when N > 0 and Δ > 0.")),
                    Paragraph(Text(
                        "Set n = D₀−D₁+t(p−q) and s = B+t(p+q). For either radius denominator "
                        + "h, put g = N eff(s) − |n| eff(h), where eff(x) is x when x is "
                        + "nonzero and 1 when x is zero. The relevant numerator vanishes when "
                        + "its denominator vanishes, so this substitution preserves each "
                        + "totalized quotient. The absolute readout is at most the radius "
                        + "exactly when g ≥ 0 and equals it exactly when g = 0. The signed "
                        + "equalities require g = 0 together with n ≥ 0 for the positive "
                        + "sign or n ≤ 0 for the negative sign.")),
                    Paragraph(Text(
                        "For D₀ = D₁, write d = |p−q| and G = B(K−d)+tK(p+q−d). "
                        + "When the readout denominator and the relevant radius denominator "
                        + "are positive, the bound and equality test tG against zero for R "
                        + "and t(G+2ted) for R₀. If c is nonzero and B and K are positive, G = 0 requires "
                        + "one sector to have energy K and the other zero, or "
                        + "d > K and B(d−K) = tK(p+q−d). At nonzero retention and K = 0, either signed "
                        + "equality at either radius is equivalent to p = q.")),
                    Paragraph(Text(
                        "At nonzero retention and B = 0, the readout is (p−q)/(p+q). "
                        + "Lean real division gives Z = 0 when p = q = 0. For K > 0 both radii "
                        + "equal 1. The endpoint +1 occurs exactly when p > 0 and q = 0, and −1 "
                        + "exactly when p = 0 and q > 0. For K = 0 the radii vanish. A 2 by 2 "
                        + "exchange block and a zero block, with both cross blocks zero, give "
                        + "p = 2, q = B = K = 0 and Z = 1 at c = 1 and U = 0.")),
                    Paragraph(Text(
                        "For unequal diagonal entries with equal diagonal energies, take "
                        + "diagonal blocks [[1,1],[1,7]] and 5I₂, with vanishing cross blocks. "
                        + "Both blocks are positive definite and D₀ = D₁ = 50. With c = 1/2 "
                        + "and U = 52, the output and both radii equal 1/201.")),
                    Paragraph(Text(
                        "With a = c = 1 and zero cross blocks, take two 2 by 2 blocks "
                        + "with diagonal 1 and off-diagonal entries 2 and 1 respectively. "
                        + "These give p = 8, q = 2, B = 4 and Z = 3/7. The choices "
                        + "K = 5, 3 and 1 give R = 5/9, 3/7 and 1/5 respectively. The "
                        + "bound can be strict, exact or false while the same imbalance exceeds K.")),
                    Paragraph(Text(
                        "If both diagonal blocks are the all-ones 2 by 2 matrix and the cross "
                        + "blocks vanish, a = c = 1 and U = 3 give p = q = 2 > K = 1, "
                        + "Z = 0 and R = 1/5. The imbalance bound permits this input with "
                        + "both individual sector energies above K.")),
                    Paragraph(Text(
                        "A vanishing original denominator requires the totalized test. "
                        + "Take the exchange block and zero block as diagonal sectors, "
                        + "with both cross blocks diag(1,0). At c = 1 and U = 0, "
                        + "B = 2, p = 2, q = K = 0 and G + 2ted = 0. "
                        + "The original radius is zero and Z = 1/2.")),
                    Paragraph(Text(
                        "A nonsymmetric counterexample shows why the two cross blocks must be "
                        + "transposes. Take diagonal blocks J₂ and I₂, upper cross block diag(1,0), "
                        + "and lower cross block zero. Then "
                        + "a = c = 1 and U = 4 give Z = 1/3 and R = 1/4 even though "
                        + "G = 0. For singleton sectors, A = diag(1,0) at c = 0 gives Z = 1, "
                        + "consistent with the unequal sector diagonal energies."))),
                DescribeRole.Theorem)),
        []));
}
