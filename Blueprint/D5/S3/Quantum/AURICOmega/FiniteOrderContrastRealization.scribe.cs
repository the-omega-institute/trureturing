using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteOrderContrastRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which rational coefficients actually occur, and what orders suffice?",
        H("Sixth-power realizations of the reflection coefficients"),
        Blocks(Describe.Lean(DescribeId.Create("sixth-power-realization"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/FiniteOrderContrastRealization.sixth_power_realizable_iff"),
            H("Exact attainable coefficients"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("On a complex vector space E consider endomorphisms U and V with "
                    + "U⁶ = V⁶ = I, U ≠ I and (V − dI)U = V − dV². Such a pair exists for a "
                    + "rational d precisely when E is nontrivial and |d| equals 1/2, 1 or 2.")),
                Paragraph(Text("Any such pair satisfies the finite-order coefficient restriction. "
                    + "Conversely, with a primitive sixth root ζ, scalar multiplication by "
                    + "(ζ,ζ⁻¹), (−1,1) and (−1,ζ) realizes 1/2, 1 and 2, respectively. "
                    + "Negating V realizes the three negative values. On a nontrivial space "
                    + "each first scalar moves a nonzero vector. On the zero space every "
                    + "endomorphism is the identity."))),
            DescribeRole.Theorem)),
        []));
}
