using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class IdentityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Two crossing wires\": the identity", H("The paper, section \"Two crossing wires\": the identity"),
        Blocks(
            Paragraph(Text("The polynomials B(r,n) and C(r,n) are Nc.Cross.mB and mC (with y an element of a ring), the matrix M is Nc.Cross.matM and Ψ = det M is Nc.Cross.psi. A state enters them as the pair of the increasing enumerations of its two sets (Nc.Cross.word).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Identity.prop_identity"),
                H("prop_identity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:identity.** \"Let Θ = 2(e₁+e₂). There are integral tensors Ψ_0, …, Ψ_Θ such that, all functions below being integer valued, (a) ∑_N Ψ_N is ⟨|Σ₁|⟩_ac ⟨|Σ₂|⟩_bd; (b) Ψ_N is a sum of at most (N+1)P(N) products of a function of (s_a, s_d) and one of (s_b, s_c); (c) Ψ_N is a sum of at most (N′+1)P(N′) products of a function of (s_a, s_b) and one of (s_c, s_d), where N′ = Θ − N.\"")))))));
}
