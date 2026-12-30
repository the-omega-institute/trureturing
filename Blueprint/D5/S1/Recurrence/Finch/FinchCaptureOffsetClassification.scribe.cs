using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Finch;

internal sealed class FinchCaptureOffsetClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Finch/FinchCaptureOffsetClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/finch2026quadraticrecurrences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A source sequence with least eventual period four has capture offset nine at lag two and six at every larger lag.",
        H("The capture offset in Finch recurrence A"),
        Blocks(
            Paragraph(Text("Fix a lag k at least two. The sequence takes values in the integers modulo three, starts with k minus one zeros and then one, and satisfies x(n)=x(n-1)+x(n-k)^2 for n greater than k. Index zero is unused. A run begins at or beyond k+1 and consists of zeros four apart with no other zeros between them. Put G=ceil((k-1)/4). The capture point z is the least endpoint of a run with G gaps. The preperiod is the least natural m such that x(n+4)=x(n) for every n greater than m.")),
            Describe.Lean(
                DescribeId.Create("finch-capture-offset-classification"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The offset under least eventual period four"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A source sequence exists for each k at least two. For every such source whose least eventual period is four, both least indices exist. Their integer difference is nine when k=2 and six otherwise. The period assumption itself forces k modulo four to be two or three. The result does not decide which lags actually have least eventual period four. The original offset-six conjecture includes k=2 and is false.")),
                    Paragraph(Text("In a late four-cycle, summing the recurrence differences shows that the number of nonzero entries is either zero or three. A zero cycle would have period one, so there is exactly one zero per four positions. A lag congruent to zero would force the value preceding that zero to vanish. A lag congruent to one would force its successor to vanish. Both contradict this zero pattern.")),
                    Paragraph(Text("Each gap between zeros reads 0,1,*,2,0. In the last gap of a capturing run, the delayed zero forces its middle entry to be one or two according to the lag residue. The resulting four-periodic pattern propagates forward by the recurrence. At k at least six, the previous gap extends this agreement back to z-5. If periodicity started before z-6, comparison with the recurrence would create a zero at s-4 and three following nonzeros, where s is the first zero of the capturing run. This would give a qualifying run ending at z-4, contradicting minimality. For k=3, the least indices are z=11 and m=5. At k=2, the repeated word 0112 gives z=9 and m=0."))),
                DescribeRole.Theorem))));

    private static Formula ResultFormula()
    {
        var k = V("k"); var x = V("x");
        var existence = All("k", Nat(), Imp(Le(D(2), k),
            Ex("x", Sequence(), Call("IsSourceSequence", k, x))));
        var offset = Sub(Cast(V("z")), Cast(V("m")));
        var split = And(Imp(Eq(k, D(2)), Eq(offset, D(9))),
            Imp(new Formula.Not(Eq(k, D(2))), Eq(offset, D(6))));
        var conclusion = Ex("z", Nat(), Ex("m", Nat(),
            And(Call("IsCapturePoint", k, x, V("z")),
                Call("IsPreperiod", x, V("m")), split)));
        var conditional = Imp(Le(D(2), k), Imp(Call("IsSourceSequence", k, x),
            Imp(Call("HasLeastEventualPeriod", x, D(4)), conclusion)));
        return And(existence, All("k", Nat(), All("x", Sequence(), conditional)));
    }
    private static Formula V(string name)=>F.Id(name);
    private static Formula Nat()=>new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Int()=>new Formula.NamedConstant(FormulaIdentifier.Create("Int"));
    private static Formula Sequence()=>new Formula.TypeArrow(Nat(),Call("ZMod",D(3)));
    private static Formula Call(string name,params Formula[] args)=>new Formula.FunctionCall(FormulaIdentifier.Create(name),[..args]);
    private static Formula P(Formula x)=>Seq(Open,x,Close);
    private static Formula Cast(Formula x)=>P(Seq(x,Colon,Sp,Int()));
    private static Formula All(string name,Formula type,Formula body)=>new Formula.Bind(FormulaQuantifier.ForAll,FormulaIdentifier.Create(name),type,body);
    private static Formula Ex(string name,Formula type,Formula body)=>new Formula.Bind(FormulaQuantifier.Exists,FormulaIdentifier.Create(name),type,body);
    private static Formula Eq(Formula x,Formula y)=>new Formula.Relation(x,FormulaRelationOperator.Equal,y);
    private static Formula Le(Formula x,Formula y)=>new Formula.Relation(x,FormulaRelationOperator.LessThanOrEqual,y);
    private static Formula Imp(Formula x,Formula y)=>new Formula.Logic(P(x),FormulaLogicOperator.Implies,P(y));
    private static Formula And(params Formula[] xs)
    {
        Formula r=P(xs[^1]);
        for(int i=xs.Length-2;i>=0;i--)r=new Formula.Logic(P(xs[i]),FormulaLogicOperator.And,r);
        return r;
    }
    private static Formula Sub(Formula x,Formula y)=>new Formula.Binary(x,FormulaBinaryOperator.Subtract,y);
}
