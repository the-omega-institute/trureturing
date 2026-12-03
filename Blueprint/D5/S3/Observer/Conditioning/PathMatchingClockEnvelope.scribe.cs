using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PathMatchingClockEnvelopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far can unknown exchanges between adjacent heights move a clock reading?",
        H("Sharp support of adjacent clock exchanges"),
        Blocks(
            Paragraph(Text("In a uniform window of N heights, multiply the joint probability matrix by N. Its row and column sums are one. If a height may move by at most one, the only entries crossing any cut lie on its single boundary edge. Comparing total row and column mass to the left of that cut shows that the two directed exchange entries there agree. Write their common value as xᵢ. The diagonal at the shared vertex is 1−xᵢ₋₁−xᵢ, with zero exterior edge weights. Every nonnegative choice satisfying these vertex inequalities therefore gives an admissible joint law. For a linear statistic, replacing diagonal mass with these two directed entries changes the identity-coupling reading by a weighted sum of the xᵢ, with the factor 1/N restored for probabilities.")),
            Describe.Lean(DescribeId.Create("sharp-path-envelope"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PathMatchingClockEnvelope.sharp_path_envelope"),
                H("Exact support for a first-vertex capacity between zero and one"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(0), Sp, Le, Sp, F.Id("b"), Sp, Le, Sp, D(1), Sp, Implies, Sp,
                    F.Id("V"), Open, F.Id("b"), Close, Sp, Eq, Sp, F.Id("B"), Sp, Plus, Sp, F.Id("b"), F.Id("G"), Sp, Land, Sp, Open, F.Id("A"), Open, F.Id("b"), Close, Sp, Iff, Sp, Open, F.Id("b"), Sp, Eq, Sp, D(0), Sp, Lor, Sp, F.Id("b"), Sp, Eq, Sp, D(1), Sp, Lor, Sp, F.Id("G"), Sp, Eq, Sp, D(0), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any finite list of real edge weights and first-vertex capacity b between zero and one, V(b) is the largest score of the fractional assignments. On a nonempty path a negative first capacity makes even x=0 infeasible. A first capacity above one is outside the residual vertex constraint. For instance, with (2,1) and b=2 the recurrence would give three but adjacent unit capacities permit at most two. The empty path has B=G=0. Prepending a weight w to a suffix with coefficients (B,G) gives (B+G,max(0,w−G)). The maximum is attained by taking either zero or the entire available capacity at each edge. Write A(b) when some binary assignment attains the full fractional maximum V(b). The displayed equivalence characterizes exactly when this happens. Other maximizers can be fractional. For example, at full capacity with weights (1,1), the assignment (1/2,1/2) attains the same score one.")),
                    Paragraph(Text("If the first exchange is x, its score is wx and the remaining path has first capacity 1−x. Induction gives the greatest remaining score B+(1−x)G. Their sum has slope w−G on the interval from zero to b. A nonpositive slope selects zero, and a positive slope selects b. Ties allow both ends. At b=0 or b=1 the successive endpoint choices stay integral. When 0<b<1 a binary assignment must take x=0 on the first edge, so the binary optimum is exactly B. Since the unrestricted optimum is B+bG, equality is then equivalent to G=0. For a single edge of weight one at b=1/2 the fractional optimum is 1/2 and the binary optimum is zero.")),
                    Paragraph(Text("The edge weights (4,7,4) illustrate why the comparison needs the suffix. At full capacity the first and third edges give eight while taking the middle edge gives seven. At any first capacity b the support is 7+b. Applied to the unknown-pairing waist decoder, the theorem justifies optimizing a fixed signed combination of Fourier observations over the path. The specific Fourier weights, the numerical margin and the 162-exposure readout are supplied by the clock experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7355116605"))),
                DescribeRole.Theorem))));
}
