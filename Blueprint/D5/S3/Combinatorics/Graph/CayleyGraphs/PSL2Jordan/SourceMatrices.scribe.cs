using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class SourceMatricesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact source matrices", H("The exact source matrices"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q"),
                DeclarationHandle.Create(Prefix + "B_q"), H("The literal projective permutation sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F, sum the complex Kronecker products Φ(g) ⊗ Φ(k) over the distinct Section 2 connections (g,k). Each Φ(g) acts on the projective line by the column convention Φ(g)eₓ = e_{g·x}. This is the literal Section 3.1 matrix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-mulvec"),
                DeclarationHandle.Create(Prefix + "B_q_mulVec"), H("Inverse pullback on columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F and a complex-valued function f on projective pairs, the value of B_q f at (x,y) is the sum of f(g⁻¹·x,k⁻¹·y) over the distinct connections (g,k)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-forward-apply"),
                DeclarationHandle.Create(Prefix + "forward_apply"), H("Forward pullback for the transpose"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F and a complex-valued function f on projective pairs, the transposed B_q acts at (x,y) by summing f(g·x,k·y) over the distinct Section 2 connections (g,k)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-column-intertwines-swap"),
                DeclarationHandle.Create(Prefix + "column_intertwines_swap"), H("Coordinate swap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F, pullback by swapping projective coordinates intertwines the transpose action with the column action of the complex B_q. The reindexing (g,k) ↦ (k⁻¹,g⁻¹) sends the first family to itself and exchanges the other two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-orbitpullback-intertwines"),
                DeclarationHandle.Create(Prefix + "orbitPullback_intertwines"), H("The exact Cayley adjacency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F and any base pair on its projective line, pullback along its componentwise orbit map intertwines the complex transposed B_q with the exact Section 2 adjacency. The outgoing targets at u have the form v = cu for distinct connections c."))),
                DescribeRole.Theorem)),
        []));
}
