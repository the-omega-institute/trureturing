using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzAxisCovarianceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance.";
    private static Formula Bind(string v, Formula domain, Formula body, FormulaQuantifier q = FormulaQuantifier.ForAll)
        => new Formula.Bind(q, FormulaIdentifier.Create(v), domain, body);
    private static Formula And(Formula p, Formula q) => new Formula.Logic(p, FormulaLogicOperator.And, q);
    private static Formula Le(Formula p, Formula q) => new Formula.Relation(p, FormulaRelationOperator.LessThanOrEqual, q);
    private static Formula Fraction(Formula x, int n) => new Formula.Fraction(x, Num(n));
    private static Formula S(Formula v) => Call("S", v);
    private static Formula N(Formula d) => Call("N", d);
    private static Formula W(Formula v, Formula i) => Call("W", v, i);

    private static Formula Coordinates()
    {
        Formula v=Id("v"), i=Id("i"), j=Id("j");
        Formula square=Call("coordinateSquare",v,i), delta=Call("delta",i,j);
        Formula one=Multiply(delta,Fraction(Subtract(S(v),square),2));
        Formula two=Multiply(delta,W(v,i));
        return Bind("v",Id("Axis"),Bind("i",Id("I"),Bind("j",Id("I"),
            And(Equal(Call("C",Num(1),v,i,j),one), Equal(Call("C",Num(2),v,i,j),two)))));
    }
    private static Formula Bilateral()
    {
        Formula d=Id("D"),v=Id("v"),w=Id("w"), b=Id("B"),x=Id("x"),y=Id("y");
        Formula observed=Call("observed",d,v,w);
        Formula exact=Equal(observed,Call("weightedSquares",d,v,w));
        Formula bound=Le(Fraction(Multiply(Multiply(S(v),S(w)),N(d)),16),observed);
        Formula sharp=And(Equal(S(x),Num(1)),And(Equal(S(y),Num(1)),And(Equal(N(b),Num(1)),
            Equal(Call("observed",b,x,y),Fraction(Num(1),16)))));
        Formula witness=Bind("B",Id("Matrices"),Bind("x",Id("Axis"),Bind("y",Id("Axis"),sharp,
            FormulaQuantifier.Exists),FormulaQuantifier.Exists),FormulaQuantifier.Exists);
        return Bind("D",Id("Matrices"),Bind("v",Id("Axis"),Bind("w",Id("Axis"),And(exact,And(bound,witness)))));
    }
    private static DocumentBlock.Describe Definition(string name,string id,string title,string text) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),DescribeRole.Definition);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "After two independent native addresses, every diagonal second moment is positive for a nonzero input axis and zero for the zero axis. The squared matrix reading satisfies a sharp lower bound.",
        H("Two-step axis covariance of native Hurwitz addresses"),Blocks(
            Definition("Axis","axis","Real axis coordinates","An axis is a three-component real vector. I denotes the index set {0,1,2}. Its squared length S(v) is the sum of the three coordinate squares."),
            Definition("rotate","rotate","Quaternion action on axes","Embed the axis as a pure imaginary quaternion and conjugate it by one of the eight Hurwitz addresses with positive scalar coordinate 1/2. The three imaginary coordinates form the rotated axis."),
            Definition("avg","average","Uniform address average","Sum the readout over all eight choices of the three independent sign bits and divide by eight."),
            Definition("iterate","steps","Independent repeated addresses","At zero steps evaluate the observable on the original axis. At each new step rotate by a fresh uniformly chosen address and average. C(n,v,i,j) denotes the resulting expected product of the two selected coordinates."),
            Definition("transfer","transfer","One-step coordinate-square transfer","For a diagonal input vector w the i-th output is half the sum of the other two entries."),
            Describe.Lean(DescribeId.Create("native-average-constant"),DeclarationHandle.Create(Prefix+"avg_const"),H("A constant native observation"),
                StatementSource.FromAuthor(Equal(Call("avgConst",Id("r")),Id("r"))),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("For every real r the mean of the constant address observation r equals r. Here avgConst(r) is the average of the eight identical entries."))),DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-average-scale"),DeclarationHandle.Create(Prefix+"avg_scale"),H("Scaling an address observation"),
                StatementSource.FromAuthor(Equal(Call("scaledMean",Id("r"),Id("f")),Multiply(Id("r"),Call("avg",Id("f"))))),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("For any real r and address function f, scaledMean(r,f) averages the pointwise products r times f(a). Distributivity over the eight terms gives r times the average of f."))),DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coordinates"),DeclarationHandle.Create(Prefix+"coordinate_moments"),H("The first two coordinate moments"),
                StatementSource.FromAuthor(Coordinates()),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("In the formula coordinateSquare(v,i) is vᵢ², delta is the Kronecker delta, and W(v,i) = (S(v)+vᵢ²)/4. Both steps give zero off-diagonal second products. After one step the diagonal entry is (S(v)−vᵢ²)/2. After two it is W(v,i).")),
                    Paragraph(Text("Expanding the eight quaternion conjugations gives the first identity. Applying the complement average again gives the second. For a coordinate axis, the one-step diagonal vanishes in its original direction, while after two steps every entry is at least one quarter of its squared length."))),DescribeRole.Theorem),
            Definition("weight","weight","Two-step diagonal weight","W(v,i) denotes one quarter of the total squared length plus the i-th coordinate square, with both terms inside the numerator."),
            Definition("reading","reading","Bilinear matrix reading","For a real three-by-three matrix D, the scalar reading on axes x and y is the sum over i and j of xᵢ Dᵢⱼ yⱼ."),
            Definition("observed","observed","Mean squared reading with retained addresses","Draw two independent trigrams on each side and square the scalar reading before averaging. Pairing left and right addresses gives a 64-letter bilateral alphabet at each of the two steps, with 4096 equally likely address histories."),
            Describe.Lean(DescribeId.Create("matrix"),DeclarationHandle.Create(Prefix+"two_step_readout"),H("The sharp squared-readout inequality"),
                StatementSource.FromAuthor(Bilateral()),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Matrices denotes all real three-by-three matrices. N(D) is the squared Frobenius norm. The function weightedSquares(D,v,w) is the sum over i and j of W(v,i) W(w,j) Dᵢⱼ². The normalized lower bound for unit axes is N(D)/16.")),
                    Paragraph(Text("Independence allows the two covariance identities to be applied in sequence. Each weight is at least one quarter of the squared axis length. The lower constant is attained with both initial axes equal to the first coordinate vector and a single unit matrix entry in the second row and second column."))),DescribeRole.Theorem))));
}
