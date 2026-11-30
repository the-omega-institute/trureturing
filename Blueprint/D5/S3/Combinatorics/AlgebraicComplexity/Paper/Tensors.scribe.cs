using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class TensorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Tensors, prices and duality\": tensors", H("The paper, section \"Tensors, prices and duality\": tensors"),
        Blocks(
            Paragraph(Text("The subsection \"Tensors\". One theorem for every numbered statement, in the order of the paper and named by its label, and one for every step of the running text that is used later. Tensors are arrays over a field K with one finite index set for each party (Ov.Ten); tensors that are restrictions of one another (Ov.Ten.Equi) are not identified, instead a spectral point has the same value on them (def_spectral_congr). The other subsections are in Paper/Gauges.lean, Paper/Extension.lean and Paper/Prices.lean.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tensors.lem_exponents"),
                H("lem_exponents"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:exponents.** \"Let φ be a spectral point on I. For every nonempty P ⊆ I there is g_φ(P) ≥ 0 with φ(⟨q⟩_P) = q ^ g_φ(P) for all q ≥ 1. The function d_φ(u,v) = g_φ({u,v}), d_φ(u,u) = 0, is a pseudometric with values in [0,1], and g_φ(P) ≤ ∑ d_φ(e) over the edges of any tree on P.\" The function d_φ is Ov.Spec.e.")))))));
}
