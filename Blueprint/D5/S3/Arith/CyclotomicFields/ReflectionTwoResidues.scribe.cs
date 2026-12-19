using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionTwoResiduesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite golden and wild row criterion.",
        H("Finite golden and wild row criterion"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-row-criterion"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTwoResidues.twoRowCriterion"),
                H("A golden unit target lies in the wild kernel exactly under a finite test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field, for finite columns i with rows gold(i), wild(i), the sums of c(i)gold(i) and c(i)wild(i) attain 1 and 0 simultaneously exactly when a single column has zero wild coordinate and nonzero gold coordinate, or a two-column determinant gold(i)wild(j)−gold(j)wild(i) is nonzero. The proof constructs the coefficients from one column or a pair. The descent of actual reflection units to these rows and their local arithmetic readings are independent field-identification obligations."))), DescribeRole.Theorem))));
}
