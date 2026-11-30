using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class FanEstimatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Prices are nonpositively curved\": the proof of Theorem thm:cn", H("The paper, section \"Prices are nonpositively curved\": the proof of Theorem thm:cn"),
        Blocks(
            Paragraph(Text("The fan, its four estimates, the claims (i) to (iv) on the seminorm N of the fan, and the end of the proof. The two sheets are indexed by Bool; x true and x false are the paper's x and v, and θ = 1/T.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/FanEstimates.thm_cn_iv_step"),
                H("thm_cn_iv_step"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The display of claim (iv): \"Let L′ = L_{i+S}, L = L_i; for n ≥ AS the new j is not negative. The distance from z gives W(P, P + S(1,−1−A)) ≥ |n²ρ(L′ − L) + ASθL′|.\" Here P = P(i,k), j = i + k + n ≥ AS, ρ = 1 − jθ/n² and θ = 1/T.")))))));
}
