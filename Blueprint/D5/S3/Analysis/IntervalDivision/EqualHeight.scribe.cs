using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalDivision;

internal sealed class EqualHeightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A continuous interval function that is monotone under interval inclusion admits an ordered equal-height division.",
        H("Equal-height interval divisions"),
        Blocks(Describe.Lean(DescribeId.Create("equal-division"),
            DeclarationHandle.Create("D5/S3/Analysis/IntervalDivision/EqualHeight.exists_division_of_intervalFunction"),
            H("Equal-height division for an interval function"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/DirectedGraphs/bourneufetal2026cliqueaggregation")),
                Blocks(Paragraph(Text("Let N be a nonnegative real number and p a positive integer. Let f be continuous on the square over [0,N] and nondecreasing under inclusion of ordered subintervals. There are points x indexed by natural numbers in [0,N] with x(0)=0 and x(p)=N. For i<p the points satisfy x(i)≤x(i+1), and every value f(x(i),x(i+1)) equals f(x(0),x(1)).")),
                Paragraph(Text("When N>0, let M be the maximum of f(z,z) on [0,N]. For ε>0, apply the diagonal-zero equal-height argument to max(0, f(s,t)+ε(t−s)−M). The positive-length pieces cover [0,N], including endpoints where cuts repeat. A piece containing a diagonal maximizer has positive clipped height, so all pieces have equal values of f(s,t)+ε(t−s). Compactness gives the division at ε=0. Constant cuts handle N=0. The hypotheses include the antisymmetric setting of the published Lemma 47. [Source](https://arxiv.org/html/2612.27179v1#Thmtheorem47)"))),
            DescribeRole.Theorem))));
}
