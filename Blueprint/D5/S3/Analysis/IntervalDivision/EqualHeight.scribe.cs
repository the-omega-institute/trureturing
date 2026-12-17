using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalDivision;

internal sealed class EqualHeightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A continuous, antisymmetric interval function that is monotone under interval inclusion admits an ordered equal-height division.",
        H("Equal-height interval divisions"),
        Blocks(Describe.Lean(DescribeId.Create("equal-division"),
            DeclarationHandle.Create("D5/S3/Analysis/IntervalDivision/EqualHeight.exists_division_of_intervalFunction"),
            H("Equal-height division for an interval function"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphInvariants/bourneufetal2026cliqueaggregation")),
            Blocks(Paragraph(Text("Let N be a nonnegative real number and p a positive integer. Let f be continuous on the square over [0,N], antisymmetric there, and nondecreasing under inclusion of ordered subintervals. There are points x indexed by natural numbers in [0,N] with x(0)=0 and x(p)=N. For i<p the points satisfy x(i)≤x(i+1), and every value f(x(i),x(i+1)) equals f(x(0),x(1)).")),
                Paragraph(Text("Add a positive multiple of the interval length to obtain strict increase at a fixed left endpoint. The clamped endpoint that reaches a given height, or reaches N first, is unique and continuous. Repeated endpoint selection and the intermediate-value theorem give a division for each positive perturbation. Compactness gives the division at zero perturbation. The existence statement is Lemma 47. [Source](https://arxiv.org/html/2612.27179v1#Thmtheorem47)"))),
            DescribeRole.Theorem))));
}
