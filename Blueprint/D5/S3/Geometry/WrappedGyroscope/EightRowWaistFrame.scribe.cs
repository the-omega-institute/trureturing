using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class EightRowWaistFrameDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/EightRowWaistFrame.";
    private static Formula V(string symbol) => F.Id(symbol);
    private static Formula Sq(string symbol) => new Formula.Power(V(symbol),Num(2));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How small can the largest waist readout be at a prescribed Frobenius norm?",
        H("The sharp peak of eight trace-free readouts"),
        Blocks(
            Paragraph(Text("For a real symmetric three-dimensional matrix M of trace zero, write x,y,z for its diagonal entries and a,b,c for M₁₂,M₁₃,M₂₃. The third diagonal entry is z=−x−y. Measure the quadratic form along the zero vector, the three coordinate axes and the four body diagonals represented by (±1,±1,±1)/2 up to sign. These body vectors have length √3/2. In these coordinates their rows are (a+b+c)/2, (a−b−c)/2, (−a+b−c)/2, (−a−b+c)/2. Each of the eight rows occurs with equal weight in the native gate calculation. Write K for the mean of their squares, P for their largest absolute value, D=x²+y²+z² and H=D+2(a²+b²+c²) for the squared Frobenius norm. Write C for the condition that the diagonal is a permutation of (P,0,−P) and the absolute off-diagonal entries are a permutation of (2P,0,0). https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7320436559")),
            Describe.Lean(DescribeId.Create("energy-peak"),DeclarationHandle.Create(Prefix+"readout_energy_peak"),
                H("Mean square and peak for every trace-free frame"),
                StatementSource.FromAuthor(Disp(Seq(V("K"),Sp,Eq,Sp,new Formula.Fraction(Seq(V("H"),Sp,Plus,Sp,V("D")),Num(16)),Sp,Land,Sp,V("H"),Sp,Le,Sp,Num(10),Sq("P"),Sp,Land,Sp,Open,V("H"),Sp,Eq,Sp,Num(10),Sq("P"),Sp,Iff,Sp,V("C"),Close))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("On squaring the four signed sums all mixed products cancel, giving the expression for K. Each diagonal lies in [−P,P]. Their sum is zero, so their absolute sum is at most 2P and their squares sum to at most 2P². Taking absolute values of the four body rows includes all sign choices up to global reversal. Hence |a|+|b|+|c|≤2P and the three off-diagonal squares sum to at most 4P². Their doubled contribution to H is at most 8P². Equality makes both bounds equalities. Each nonnegative product |d|(P−|d|) must vanish on the diagonal, with absolute sum 2P. Thus for P>0 exactly two diagonal entries have magnitude P and trace zero forces opposite signs. Off the diagonal, each magnitude is either zero or 2P and their sum is 2P. These conditions suffice by direct squaring. At P=0 the frame is zero. For fixed P>0 there are 6 choices of diagonal and 6 signed off-diagonal choices. The 12 with a zero determinant couple the two nonzero diagonal axes. The other 24 have the same Frobenius energy and peak."))),DescribeRole.Theorem),
            Paragraph(Text("For any real scale t take the matrix B(t) with upper-left block ((t,2t),(2t,−t)) and zero final row and column. Let L denote the assertion that |t|≤P(M) for every trace-free frame M with H(M)=10t². Write H and P below for the block's own energy and peak.")),
            Describe.Lean(DescribeId.Create("block-witness"),DeclarationHandle.Create(Prefix+"block_extremizer"),
                H("The scaled block attains equality"),
                StatementSource.FromAuthor(Disp(Seq(V("H"),Sp,Eq,Sp,Num(10),Sq("t"),Sp,Land,Sp,V("P"),Sp,Eq,Sp,new Formula.Absolute(V("t")),Sp,Land,Sp,V("L")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Direct substitution gives P=|t|, including t=0. By the first theorem, on the whole energy shell 10t²≤10P², and nonnegativity gives |t|≤P. For an energy shell H=2e² with e≥0 this proves that the minimum possible peak over trace-free frames is e/√5. The block with t=e/√5 attains it.")),
                    Paragraph(Text("For a physical pair of unit pointers u,v making angle E the difference matrix uuᵀ−vvᵀ has eigenvalues e,0,−e, with e=|sin E|. The scaled block has precisely those eigenvalues because the square of its upper-left block is 5t² times the identity. An orientation-preserving orthogonal change of eigenframe realizes it from any such pointer pair under arbitrary common three-dimensional rotation. This spectral orbit argument and the native-address multiplicity are geometric inputs from the source. The two formal statements concern the real coordinate frame, the eight explicit rows and the attaining block. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7321348743"))),DescribeRole.Theorem))));
}
