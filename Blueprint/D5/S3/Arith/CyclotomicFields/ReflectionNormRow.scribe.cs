using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionNormRowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Invariance of the finite golden-target test under common wild-row calibration.",
        H("Invariance of the finite golden-target test under common wild-row calibration"),
        Blocks(
            Describe.Lean(DescribeId.Create("scaled-wild-row-criterion"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionNormRow.scaled_wild_row_criterion"),
                H("A nonzero common calibration leaves exactly the same two-row tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a finite gold and wild row over a field, let normRow(i)=scale·wild(i) with scale≠0. A coefficient vector realizing unit golden total and zero measured normRow total exists exactly under the same single-column zero or nonzero two-column determinant criterion as for the original wild row. This uses the existing finite row theorem; multiplying a whole row by one nonzero scalar preserves the zeros and the determinant test. The existence of this common scalar for actual norm-determinant residues is a number-theoretic attachment outside this algebraic statement."))), DescribeRole.Theorem))));
}
