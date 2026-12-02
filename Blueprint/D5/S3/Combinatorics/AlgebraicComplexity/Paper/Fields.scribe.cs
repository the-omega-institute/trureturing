using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class FieldsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All fields and exact algebraic complexity", H("All fields and exact algebraic complexity"),
        Blocks(
            Paragraph(Text("Transfer the polynomial identities and circuit bounds to all fields of each characteristic.")),
            Describe.Lean(DescribeId.Create("thm-allfields-fixed"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields_fixed"),
                H("thm_allfields_fixed"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The same coefficient 1/1600² works over every field. A characteristic-dependent threshold gives the Hamiltonian-cycle inequality, and also the permanent inequality outside characteristic two. When the index is neither zero nor prime, no field has that characteristic and threshold zero suffices.")))),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields"),
                H("thm_allfields"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The Hamiltonian cycle bound holds in all characteristics, and the permanent bound holds outside characteristic two.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.cor_allclasses"),
                H("cor_allclasses"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Field-by-field bounds separate the exact nonuniform classes.")))))));
}
