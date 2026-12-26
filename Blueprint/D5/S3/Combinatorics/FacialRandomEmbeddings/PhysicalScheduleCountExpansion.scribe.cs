using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class PhysicalScheduleCountExpansionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual physical schedule count polynomial", H("Exact falling factorial expansion"), Blocks(
            Describe.Lean(DescribeId.Create("actual-monic-count-expansion"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleCountExpansion.actual_monic_count_expansion"),
                H("Literal count masses determine the full monic polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual monic schedule size polynomial is exactly the finite falling factorial sum over excess-five and excess-two counts and the forced residual excess-one count. Its coefficients use the literal raw inventory normalized to weights one, seven halves, and 2401 over 256. The proof uses the actual protected physical count mass factorial formula and actual fixed-domain inventory, then polynomial interpolation on genuine integer site counts. Equality holds as a rational polynomial, hence at every rational argument; noninteger arguments are algebraic evaluations, not physical site counts. The 2-adic valuation and automaticity theorems remain separate written mathematics."))), DescribeRole.Theorem))));
}
