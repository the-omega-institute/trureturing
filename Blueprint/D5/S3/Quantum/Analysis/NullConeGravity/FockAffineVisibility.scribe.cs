using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class FockAffineVisibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two displaced Fock rotations give an explicit vacuum visibility for their group commutator.",
        H("Vacuum visibility of displaced Fock rotations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fock-affine-visibility"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility.covariance_and_visibility"),
                H("Weyl covariance and exact commutator visibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let R₁ and R₂ be commuting complex-linear isometric equivalences on the one-particle space with its chosen Hilbert basis. The Fock lift Γ(R) acts on coherent exponential vectors by sending the label x to Rx. It obeys Γ(R)W(z)=W(Rz)Γ(R).")),
                    Paragraph(Text("For Uⱼ=W(−vⱼ)Γ(Rⱼ)W(vⱼ), the vacuum matrix coefficient of U₁U₂U₁⁻¹U₂⁻¹ has modulus exp(−‖z‖²/2), where z=(R₁−I)(R₂−I)(v₂−v₁). The proof compares the two orders U₁U₂ and U₂U₁. Their common rotation cancels, and the Weyl product law gives a phase of modulus one and the stated displacement.")),
                    Paragraph(Text("The radiation experiment supplies the continuum one-particle multipliers and the physical limit. [Late radiation ordered readings](https://github.com/the-omega-institute/trureturing-experiments/pull/3109)"))),
                DescribeRole.Theorem)
        ), []));
}
