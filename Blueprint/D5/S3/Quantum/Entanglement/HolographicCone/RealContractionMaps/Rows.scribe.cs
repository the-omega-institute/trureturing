using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class RowsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows",
            "Signed affine rows and boundary consistency.", "finite-mathematical-argument"),
        H("Rows"),
        Blocks(
            Paragraph(Text("Signed affine inequalities encode contraction bounds on the disjoint union of input labels and terminal labels.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Node"),
                H("Node"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The split-graph vertex type is the disjoint union of all Boolean input labels and the finite party type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Edge"),
                H("Edge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A split-graph edge is an ordered pair of split-graph vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.Vars"),
                H("Vars"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A variable vector assigns an output scalar to every pair of an input label and a right coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.label"),
                H("label"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("On input vertices the left label is the vertex itself; on terminal vertices it is that party's left occurrence vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.pot"),
                H("pot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A variable vector extends to all split-graph vertices by retaining its values on input vertices and imposing the prescribed right zero-one labels on terminals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry5"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.lengthE"),
                H("lengthE"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The length of a split-graph edge is the left-coefficient weighted distance between its two left labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry6"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.signK"),
                H("signK"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The scalar sign attached to a Boolean is one for true and negative one for false."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry7"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.grad"),
                H("grad"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The oriented gradient of a potential on an ordered edge is its value at the first endpoint minus its value at the second."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry8"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row"),
                H("row"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each affine row is the signed, right-coefficient weighted output gradient sum on one edge minus that edge's input length."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry9"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.row_affine"),
                H("row_affine"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every signed edge row satisfies the affine scaling identity: its value at f plus t times g equals its value at f plus t times the difference between its values at g and zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry10"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.ZeroConsistent"),
                H("ZeroConsistent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Whenever two parties have identical left occurrence labels, they agree in every right coordinate whose coefficient is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry11"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_contract"),
                H("rows_contract"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If all signed affine rows are nonpositive at a variable vector, its extended output potentials satisfy the weighted contraction bound on every split-graph edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry12"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows.rows_to_rcm"),
                H("rows_to_rcm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A variable vector satisfying every affine row, together with zero-weight boundary consistency, gives a box real contraction map."))),
                DescribeRole.Theorem))));
}
