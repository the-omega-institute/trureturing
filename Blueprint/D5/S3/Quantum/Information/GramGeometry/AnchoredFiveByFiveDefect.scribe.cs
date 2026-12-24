using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class AnchoredFiveByFiveDefectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared Frobenius distance from a fixed five-by-five Gram perturbation to the sharp purity orbit.",
        H("The fixed five-by-five spectral defect"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-defect-all-rotations-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.all_rotations_gap"),
                H("Distance comparison for every product rotation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the real casts S and W of the rational model matrices and write R(t) = S − tW. " +
                        "Let P and Q be real five-by-five matrices with PᵀP = QᵀQ = I " +
                        "and det(P) = det(Q) = 1. For U = P ⊗ Q and T = UᵀSU, every t ≥ 0 gives " +
                        "‖R(t) − T‖² − ‖R(t) − S‖² ≥ (1 − 2t)‖S − T‖², with Frobenius norms. " +
                        "For 0 ≤ t < 1/2 the comparison is strict whenever T differs from S. " +
                        "The identity pair attains the minimum, so S is the unique nearest orbit matrix.")),
                    Paragraph(Text(
                        "The normalized matrix S/25 is a sharp flat purity maximizer. Its proper product " +
                        "rotation orbit is the full normalized maximizing class by the existing classification."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-defect-orbit-ratio"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect.concrete_orbit_ratio"),
                H("Attained ratio for the fixed perturbation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 0 < t < 1/4 let h = 5 − λmax(R(t)) and let d be the least squared Frobenius " +
                        "distance from R(t) to the raw product rotation orbit above. Then h > 0 and " +
                        "125/44 < d/h² ≤ 125/44 + t/100. The all-rotations comparison shows that " +
                        "d = ‖R(t) − S‖².")),
                    Paragraph(Text(
                        "A separate feasibility check gives positive semidefiniteness and raw real " +
                        "product-flatness for 0 ≤ t ≤ 1. The ratio uses the deficit in the largest eigenvalue " +
                        "of the raw perturbation. The anchored distance formula at eigenvalue five uses " +
                        "the deficit in the sum of the five largest eigenvalues.")),
                    Paragraph(Text(
                        "Lean checks the rational partial-transpose, projector and trace-square identities, " +
                        "the endpoint factorization and all 22 endpoint weights in the kernel."))),
                DescribeRole.Theorem))));
}
