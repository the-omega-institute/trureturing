using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AdjacentGridTransportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/Measures/AdjacentGridTransport.";
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Abs(Formula a) => new Formula.Absolute(a);
    private static Formula All(string v, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), domain, body);
    private static Formula Sum(Formula i, Formula body) =>
        F.Seq(new Formula.Subscript(F.Sum,i), F.Open,body,F.Close);
    private static Formula P(Formula p, Formula i) => new Formula.Apply(p,[i]);
    private static Formula Pos(Formula v) => Call("max",v,Num(0));

    private static Formula Statement(bool profile = false)
    {
        Formula n=Id("n"), k=Id("k"), p=Id("p"), t=Id("t"), i=Id("i"), j=Id("j");
        Formula real=Id("R"), grid=Call("Fin",n), next=Add(k,Num(1));
        Formula pi=P(p,i), A=Sum(i,Multiply(Pos(Subtract(k,i)),pi));
        Formula B=Sum(i,Multiply(Pos(Subtract(i,next)),pi));
        Formula D=Sum(j,Abs(Subtract(Call("cumulative",p,j),Call("adjacentCut",k,j,t))));
        Formula Q=Sum(i,Multiply(Multiply(Subtract(i,k),Subtract(i,next)),pi));
        Formula valid=new Formula.Relation(next,FormulaRelationOperator.LessThan,n);
        Formula weights=And(All("i",grid,Le(Num(0),pi)),Equal(Sum(i,pi),Num(1)));
        Formula mean=Equal(Sum(i,Multiply(i,pi)),Add(k,t));
        Formula parameter=And(Le(Num(0),t),Le(t,Num(1)));
        Formula conclusion=And(Equal(D,Add(Add(A,B),Abs(Subtract(A,B)))),Le(D,Q));
        Formula assumptions=And(And(valid,weights),And(parameter,mean));
        if (profile)
        {
            Formula s=Add(Pos(Subtract(k,i)),Pos(Subtract(i,next)));
            Formula total=Multiply(Num(2),Add(A,B));
            Formula remainder=Sum(i,Multiply(Multiply(s,Subtract(s,Num(1))),pi));
            assumptions=And(weights,mean);
            conclusion=And(Equal(D,Add(Add(A,B),Abs(Subtract(A,B)))),
                And(Le(D,total),And(Le(total,Q),Equal(Q,Add(total,remainder)))));
        }
        return All("n",Id("N"),All("k",grid,All("p",new Formula.TypeArrow(grid,real),
            All("t",real,Imp(assumptions,conclusion)))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cut distance from an integer-grid distribution to the adjacent law of the same mean is determined by its two tail overshoots.",
        H("Transport to two adjacent grid points"),
        Blocks(
            Describe.Lean(DescribeId.Create("cumulative"),DeclarationHandle.Create(Prefix+"cumulative"),
                H("Cumulative mass across a grid cut"),StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(
                    "The cut following j carries the total mass on sites i at most j."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("adjacent-cut"),DeclarationHandle.Create(Prefix+"adjacentCut"),
                H("Cumulative masses of the adjacent law"),StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(
                    "In the adjacent probability-law regime the weights at k and k+1 are 1-t and t. Their cumulative mass is zero before k, "
                    +"1-t at k, and one after k."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("tail-remainder"),DeclarationHandle.Create(Prefix+"cut_distance_tail_remainder"),
                H("The quadratic remainder at an arbitrary cut"),StatementSource.FromAuthor(Statement(profile:true)),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Fix any grid site k and let t be the mean minus k. The comparison profile is zero before k, " +
                        "1-t at k and one after k. These formulas also apply at the final site or when t lies outside the unit interval.")),
                    Paragraph(Text("Let s be the distance from a site to the integer interval [k,k+1]. Its expected value is the sum of both tail overshoots. " +
                        "At each integer site the quadratic cost is s(s+1). Twice the mean distance therefore leaves exactly the mean of s(s-1). " +
                        "The residual is nonnegative, and it vanishes precisely when all positive mass has distance zero or one.")),
                    Paragraph(Text("For example, equal masses at 0 and 3 compared at k=1 give two overshoots of one half. " +
                        "The cut discrepancy is one, and twice the total overshoot and the quadratic cost are both two."))),DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cut-distance"),DeclarationHandle.Create(Prefix+"cut_distance_eq_and_le"),
                H("Tail overshoots determine the cut distance"),StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Indices run from zero through n-1. The cut distance sums absolute differences of cumulative masses. "
                        +"A mass on the left crosses k-i cuts before reaching k; a mass on the right crosses i-k-1 cuts before reaching k+1. "
                        +"These contributions give the two expected positive-part overshoots.")),
                    Paragraph(Text("The common mean fixes the discrepancy at the central cut as the signed difference between the overshoots. "
                        +"The sum of both overshoots and the absolute central discrepancy equals twice the larger overshoot. "
                        +"At each integer site the quadratic excess dominates twice either one-sided distance.")),
                    Paragraph(Text("For sharpness take weights one half each at 0 and 2 and compare them with unit mass at 1. "
                        +"With k=1 and t=0 the discrepancies at cuts 0 and 1 both have magnitude one half. "
                        +"The cut distance and expected quadratic excess are both one."))),DescribeRole.Theorem))));
}
