using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class UnbiasedGapVarianceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/Measures/UnbiasedGapVariance.";
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(a, op, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Together(params Formula[] terms)
    {
        Formula tail = terms[^1];
        for (int i = terms.Length - 2; i >= 0; i--) tail = Logic(terms[i], FormulaLogicOperator.And, tail);
        return tail;
    }
    private static Formula Member(Formula v, Formula grid) => new Formula.Relation(v, FormulaRelationOperator.MemberOf, grid);
    private static Formula Sum(Formula grid, Formula term) =>
        F.Seq(new Formula.Subscript(F.Sum, Member(Id("y"), grid)), F.Open, term, F.Close);
    private static Formula Statement()
    {
        Formula R=Id("R"), grid=Id("G"), p=Id("p"), x=Id("x"), a=Id("a"), b=Id("b"), y=Id("y");
        Formula w=Call("p",y), v=Call("squaredError",grid,p,x), q=Call("adjacent",a,b,x);
        Formula qy=Call("adjacent",a,b,x,y), floor=Multiply(Subtract(x,a),Subtract(b,x));
        Formula rem=Sum(grid,Multiply(w,Multiply(Subtract(y,a),Subtract(y,b))));
        Formula test=Together(new Formula.Relation(a,FormulaRelationOperator.LessThan,b),
            Member(a,grid),Member(b,grid),All("y",grid,Logic(Le(y,a),FormulaLogicOperator.Or,Le(b,y))),
            Le(a,x),Le(x,b),All("y",grid,Le(Num(0),w)),Equal(Sum(grid,w),Num(1)),
            Equal(Sum(grid,Multiply(w,y)),x));
        Formula result=Together(Equal(v,Add(floor,rem)),Le(floor,v),
            Logic(Equal(v,floor),FormulaLogicOperator.Iff,All("y",grid,Equal(w,qy))),
            Equal(Subtract(Call("sharedSquare",x),Sum(grid,Multiply(w,Call("sharedSquare",y)))),
                Multiply(new Formula.Fraction(Num(8),Num(9)),v)),
            All("y",R,Le(Num(0),qy)),Equal(Sum(grid,qy),Num(1)),Equal(Sum(grid,Multiply(qy,y)),x),
            Equal(Call("squaredError",grid,q,x),floor));
        return All("G",Id("FiniteRealGrids"),All("p",new Formula.TypeArrow(R,R),All("x",R,All("a",R,All("b",R,
            Logic(test,FormulaLogicOperator.Implies,result))))));
    }
    private static DocumentBlock.Describe Definition(string name,string id,string title,string text) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among all draws from a finite real grid with a fixed mean between neighboring levels, their two-point mixture uniquely minimizes squared error on the grid.",
        H("Unbiased rounding between adjacent real levels"),Blocks(
            Definition("squaredError","error","Mean squared rounding error","For a finite set G of real levels, sum p(y) times the squared distance from y to x. When the grid weights are nonnegative with total one and mean x, this sum is the conditional variance at x."),
            Definition("adjacent","law","The neighboring two-point law","The lower level a receives (b−x)/(b−a), the upper level b receives (x−a)/(b−a), and every other level receives zero. At either endpoint the draw is deterministic."),
            Describe.Lean(DescribeId.Create("reading"), DeclarationHandle.Create(Prefix + "sharedSquare"),
                H("The shared-phase quadratic reading"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The polynomial F(x)=(16x−8x²)/9 is defined on the full real line. In the paired octant experiment, x=sin²θ is a transverse fraction in [0,1], and each sampled register level also belongs to [0,1]. At each fixed phase θ, draw a register level Y with conditional mean x. Both routes share θ and the realized Y. Conditional on θ and on each realized Y, average all sixteen ordered tetrahedral input/detector direction pairs with weight 1/16 each. For each observed y, one may enumerate all sixteen settings, or draw the direction pair uniformly and independently of the rounding draw at each fixed phase.")),
                    Paragraph(Text("For the paths i→k and i→j→k, parallel transport sends the starting tangent j to j and −i at k. At level y prepare the pure unit spinors qD=αk+βj and qB=αk−βi with β²=y and α²=1−y. Their vector coordinates are (0,β,α) and (−β,0,α). The pure-spinor action has matrix 2qqᵀ−I. Subtracting the two matrices gives D with diagonal (−2y,2y,0) and entries 2αβ at positions 13,31,23,32, with every other entry zero. Each tetrahedral sign vector has coordinate product +1. The four vectors have second-moment matrix I under uniform sampling since each coordinate has square one and each off-diagonal product averages to zero. The normalized signed contrast for the pair u,v is uᵀDv/3. Averaging its square under the sixteen equal weights therefore gives the squared Frobenius norm of D divided by nine, namely (8y²+16y(1−y))/9=F(y). This value holds for either sign of αβ. A common orthogonal change of the input or detector frame preserves that norm.")),
                    Paragraph(Text("The ideal mean squared difference of the signed readings is F(x), the rounded mean is the conditional expectation of F(Y), and their difference is eight ninths of the conditional variance of Y. The experiment and its derivation are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7292037512."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("optimum"),DeclarationHandle.Create(Prefix+"optimal_unbiased_gap"),
                H("The sharp conditional variance and the unique minimizing law"),
                StatementSource.FromAuthor(Statement()),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Let a and b be consecutive points of G with a<b and a≤x≤b. No restriction on the spacing elsewhere is needed. Subtracting the affine chord of the square leaves the product (y−a)(y−b), which is nonnegative at every grid point and positive away from a and b.")),
                    Paragraph(Text("After averaging, this product gives the precise excess over (x−a)(b−x). Equality forces zero mass at every other level. The total mass and the prescribed mean then fix both endpoint probabilities. Conversely these weights are nonnegative, sum to one, have mean x, and attain the bound. Uniqueness concerns the values of the weights on G.")),
                    Paragraph(Text("For the specified quadratic reading, the ideal value minus the mean reading after the draw is exactly eight ninths of the conditional variance. Its least loss at x is therefore eight ninths of (x−a)(b−x)."))),DescribeRole.Theorem))));
}
