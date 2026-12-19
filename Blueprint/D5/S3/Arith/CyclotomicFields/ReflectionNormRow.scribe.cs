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
                Blocks(Paragraph(Text("Given a finite gold and wild row over a field, let normRow(i)=scale·wild(i) with scale≠0. A coefficient vector realizing unit golden total and zero measured normRow total exists exactly under the same single-column zero or nonzero two-column determinant criterion as for the original wild row. This uses the existing finite row theorem; multiplying a whole row by one nonzero scalar preserves the zeros and the determinant test. The arithmetic application, under the stated totally ramified degree-p completion over Q_p, writes u−1=πz and uses the determinant of multiplication by u−1. Dividing its norm by p and reducing gives the common unit factor N(π)/p modulo p times the p-th power of the residue of z, which is that residue. The field norm and residue identification supplying this common scale are additional hypotheses for the Lean criterion."))), DescribeRole.Theorem))));
}
