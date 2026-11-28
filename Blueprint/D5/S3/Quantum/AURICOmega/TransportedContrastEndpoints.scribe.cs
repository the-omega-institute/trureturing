using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class TransportedContrastEndpointsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When are the two differences in a reflected four-point table jointly nonnegative?",
        H("The form on two reflected differences"),
        Blocks(Describe.Lean(DescribeId.Create("reflected-reading-contrast"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff"),
            H("An exact criterion on one four-point table"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let G be a symmetric rational four-by-four table with ones on "
                    + "the diagonal. Index it from zero and assume G₀₃ = G₁₂ and G₁₃ = G₀₂. "
                    + "Write A = 1 − G₀₁, C = 1 − G₂₃, and d = G₀₂ − G₁₂.")),
                Paragraph(Text("The Gram expression on every weight vector (u,−u,v,−v) is "
                    + "nonnegative exactly when A and C are nonnegative and d² ≤ AC. "
                    + "Expanding the expression gives twice Au² + 2duv + Cv², with the factor "
                    + "of two multiplying the whole binary form.")),
                Paragraph(Text("For necessity, test the two coordinate axes and apply the "
                    + "Cauchy–Schwarz inequality for a symmetric positive semidefinite "
                    + "bilinear form. Conversely, when A is positive, multiplying the binary "
                    + "form by A gives (Au + dv)² + (AC − d²)v². When A is zero, the "
                    + "determinant bound forces d = 0, leaving the nonnegative term Cv²."))),
            DescribeRole.Theorem)),
        []));
}
