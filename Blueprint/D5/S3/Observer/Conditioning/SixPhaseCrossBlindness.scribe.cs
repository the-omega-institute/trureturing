using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SixPhaseCrossBlindnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When can a calibration delay conceal every half-turn difference of a second delay?",
        H("Cross calibration with different six-phase delays"),
        Blocks(
            Paragraph(Text("Place two independent delays on the six roots of unity. Weight a(k)b(k+j) records an ordered pair with relative lag j. A half turn adds three to j, and g(j) is the original mass minus the shifted mass. For each input a set x=a(0)−a(3), y=a(4)−a(1), z=a(2)−a(5). The parity coordinate is P(a)=x+y+z. The first moment has Cartesian coordinates C(a)/2 and √3 S(a)/2, where C(a)=2x−y−z and S(a)=z−y. Write F(a) for simultaneous vanishing of C(a) and S(a).")),
            Describe.Lean(DescribeId.Create("six-phase-cross-blind"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SixPhaseCrossBlindness.cross_blind_iff"),
                H("Complete cancellation in the six relative lag cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("j"), Comma, Sp, F.Id("g"), Open, F.Id("j"), Close, Sp, Eq, Sp, D(0), Close,
                    Sp, Leftrightarrow, Sp, F.Id("P"), Open, F.Id("a"), Close, F.Id("P"), Open, F.Id("b"), Close, Sp, Eq, Sp, D(0),
                    Sp, Land, Sp, Open, F.Id("F"), Open, F.Id("a"), Close, Sp, Lor, Sp, F.Id("F"), Open, F.Id("b"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write u,v,w for g(0), g(2), g(4). The three opposite lags negate these. Direct expansion of the ordered cyclic pairs gives u+v+w=P(a)P(b), 2(2u−v−w)=C(a)C(b)+3S(a)S(b) and 2(v−w)=C(a)S(b)−S(a)C(b). The sum equation measures the parity channel. The other two equations measure the real and imaginary parts of the product of the conjugate first moment of a and the first moment of b. The sign convention uses b(k+j).")),
                    Paragraph(Text("If both Cartesian products vanish, squaring the real product and adding three times the square of the imaginary product gives (C(a)²+3S(a)²)(C(b)²+3S(b)²)=0. Thus at least one input is silent at the first frequency. Conversely that silence and the vanishing parity product force u=v=w=0 by the three linear equations. No normalization or positivity of the arrays is required for this algebraic result.")),
                    Paragraph(Text("As a probability example, choose a uniformly on residues 0,2,4 and b uniformly on 0,1. Their six ordered differences are all different. Every lag has mass 1/6, and adding three changes nothing. Yet a against itself has only even lags, while b against itself is supported on 0,1,5. Each of these self-laws is disjoint from its own half turn. These supports are minimal when both self-comparisons separate perfectly. One input must be silent only at the first frequency and the other only at parity. A positive two-point zero first moment uses equal antipodal masses and is also silent at parity. With three points and a nonzero parity moment, their triangle must strictly contain zero. Its three cyclic gaps are at most two sixth-turns and sum to six, forcing an equilateral triangle with equal weights. A parity-silent input needs a point of each parity. At size two the weights agree and a nonzero first moment excludes opposite ends, leaving an adjacent edge. There are two choices for the triangle, six for the edge and two assignments to the blocks. In the transported-tangent model, a common mounting factor cancels and the relative phase is z₀ times ζ raised to the lag V−U, with ζ a primitive sixth root. The two routes differ by the fixed multiplier −1, so the lag shifts by three cells. Independent draws justify multiplying the two delay masses to form each ordered pair. If the experiment retains only a function of the relative phase, equal lag laws give equal record laws. The converse is guaranteed when the readout distinguishes all six cells. A cosine alone can identify several cells, while retaining the individual phase records permits a different observation. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7354393196"))),
                DescribeRole.Theorem))));
}
