using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class InertTriangleTailObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive triangular reconstruction has a native source obstruction after all square dilations.",
        H("A prime square and positive triangular reconstruction"),
        Blocks(Describe.Lean(
            DescribeId.Create("repair-samples"),
            DeclarationHandle.Create("D5/S3/Weil/Separator/InertTriangleTailObstruction.repair_samples"),
            H("Complete repair of a single prime-square sample"),
            StatementSource.FromAuthor(RepairStatement()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("If the native samples vanish off p² for prime p, the complete square "
                + "repair has the same weight exactly at p² and p, for integer addresses n≥2. "
                + "The only solutions of n^(2^j)=p² in this range are (n,j)=(p²,0) and (p,1). "
                + "This source-transport helper is used by the native majorant stability theorem."))),
            DescribeRole.Theorem), Describe.Lean(
            DescribeId.Create("native-square-repair-triangle-tail-obstruction"),
            DeclarationHandle.Create("D5/S3/Weil/Separator/InertTriangleTailObstruction.native_square_repair_triangle_tail_obstruction"),
            H("A quantitative obstruction beyond a fixed head"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For a native even smooth compact complex test f, write w_f(n)="
                    + "Re C_f(log n)/sqrt(n), where C_f(t)=integral f(x) conjugate(f(x-t)) dx. "
                    + "For integer n≥2, its complete square repair is U_f(n)=sum over j≥0 "
                    + "of w_f(n^(2^j)); compact support makes this sum finite. "
                    + "For positive scales z_i, V(n)=sum a_i max(1/n-1/z_i,0) is a positive "
                    + "triangular mixture when a_i≥0. The integer q need not be prime in the theorem.")),
                Paragraph(Text("Choose a nonzero nonnegative even smooth bump b of outer radius "
                    + "e=1/(4(p²+1)), and set f(x)=b(x-log p)+b(x+log p). Let m=integral b²>0. "
                    + "The two self-correlation peaks lie at zero; the cross peaks lie at ±2 log p. "
                    + "The logarithmic gap between unequal positive integers isolates exactly p² "
                    + "among all integer samples n≥2. Consequently w_f(n)=m/p at p² and is zero "
                    + "at every other such integer. The source is real and nonnegative everywhere.")),
                Paragraph(Text("Primality of p makes n^(2^j)=p² possible only at (n,j)=(p²,0) "
                    + "or (p,1). For n≥2 the infinite square repair therefore has only these two levels: "
                    + "U_f(q)=0 for 2≤q<p, while U_f(p)=m/p. This calculation preserves the "
                    + "square-root weight in the original native prime functional.")),
                Paragraph(Text("Every triangular generator satisfies p T_z(p)≤q T_z(q), since "
                    + "n T_z(n)=max(1-n/z,0) decreases with n. Nonnegative finite sums preserve "
                    + "this ordering. If δ bounds the two sample errors, then V(q)≤δ and "
                    + "V(p)≥m/p-δ, hence m≤(p+q)δ. A correction vanishing above N<q changes "
                    + "neither sample. If V(p)>0, at least one active generator has finite scale "
                    + "z>p and satisfies the strict ordering p T_z(p)<q T_z(q); the finite mixture "
                    + "inherits it. If V(p)=0, its error is at least m/p. Thus every finite mixture "
                    + "has error strictly larger than m/(p+q). This constant is the sharp infimum "
                    + "approached by a single suitably weighted generator as its scale tends to infinity.")),
                Paragraph(Text("The original prime-square summand has value 2 log(p)m/p, "
                    + "using Λ(p²)=log p and the two equal signed-log evaluations. Under an "
                    + "inert-prime coefficient λ(p)=2 log p in the allowed residue class, "
                    + "the repaired value λ(p)U_f(p) is the same 2 log(p)m/p. "
                    + "This arithmetic interpretation is distinct from the "
                    + "formal source and cone theorem. No assertion of universal inert-prime "
                    + "availability, full explicit-formula transport, or positivity of the complete "
                    + "Weil form is included. The obstruction restricts positive triangular "
                    + "reconstruction. The head correction may depend on f, while remaining "
                    + "supported on n≤N<q. Mixtures with signed coefficients or corrections "
                    + "whose support reaches q fall outside the theorem."))), DescribeRole.Theorem)), []));

    private static Formula RepairStatement()
    {
        Formula p=F.Id("p"),f=F.Id("f"),B=F.Id("B"),n=F.Id("n");
        Formula nat=Call("Nat"),real=Call("Real"),square=new Formula.Power(p,D(2));
        Formula sample=ForAll([Bound("n",nat)],Implies(Le(D(2),n),
            Eq(Call("nativePrimeWeight",f,n),Call("ite",Eq(n,square),B,D(0)))));
        Formula result=ForAll([Bound("n",nat)],Implies(Le(D(2),n),
            Eq(Call("squareRepair",f,n),Add(Call("ite",Eq(n,square),B,D(0)),
                Call("ite",Eq(n,p),B,D(0))))));
        return Disp(ForAll([Bound("p",nat),Bound("f",Call("WeilTestFunction")),Bound("B",real)],
            Implies(Call("Prime",p),Implies(sample,result))));
    }

    private static Formula Statement()
    {
        Formula p=F.Id("p"), q=F.Id("q"), n=F.Id("n"), x=F.Id("x"), m=F.Id("m"), f=F.Id("f"),
            N=F.Id("N"), k=F.Id("k"), a=F.Id("a"), z=F.Id("z"), i=F.Id("i"), c=F.Id("c");
        Formula nat=Call("Nat"), real=Call("Real");
        Formula wp=Call("nativePrimeWeight",f,n), repairP=Call("squareRepair",f,p), repairQ=Call("squareRepair",f,q);
        Formula sourceReal=ForAll([Bound("x",real)], All(Eq(Call("im",Apply(f,x)),D(0)),Le(D(0),Call("re",Apply(f,x)))));
        Formula samples=ForAll([Bound("n",nat)], Implies(Le(D(2),n),
            Eq(wp,Call("ite",Eq(n,new Formula.Power(p,D(2))),new Formula.Fraction(m,p),D(0)))));
        Formula coeffs=ForAll([Bound("i",Call("Fin",k))],Le(D(0),Apply(a,i)));
        Formula scales=ForAll([Bound("i",Call("Fin",k))],Lt(D(0),Apply(z,i)));
        Formula head=ForAll([Bound("n",nat)],Implies(Lt(N,n),Eq(Apply(c,n),D(0))));
        Formula errorQ=Call("abs",Sub(Add(Call("triangleMixture",a,z,q),Apply(c,q)),repairQ));
        Formula errorP=Call("abs",Sub(Add(Call("triangleMixture",a,z,p),Apply(c,p)),repairP));
        Formula gap=ForAll([Bound("k",nat),Bound("a",Call("Function",Call("Fin",k),real)),
            Bound("z",Call("Function",Call("Fin",k),real))],
            Implies(coeffs,Implies(scales,ForAll([Bound("c",Call("Function",nat,real))],
                Implies(head,Lt(new Formula.Fraction(m,Add(p,q)),Call("max",errorQ,errorP)))))));
        Formula conclusion=new Formula.BindMany(FormulaQuantifier.Exists,
            [Bound("f",Call("WeilTestFunction")),Bound("m",real)],
            All(Lt(D(0),m),sourceReal,samples,Eq(repairQ,D(0)),Eq(repairP,new Formula.Fraction(m,p)),gap));
        return Disp(ForAll([Bound("p",nat),Bound("q",nat),Bound("N",nat)],
            Implies(Call("Prime",p),Implies(Le(D(2),q),Implies(Lt(q,p),Implies(Lt(N,q),conclusion))))));
    }
    private static Formula.BoundVariable Bound(string n, Formula t)=>new(FormulaIdentifier.Create(n),t);
    private static Formula Call(string n, params Formula[] args)=>new Formula.FunctionCall(FormulaIdentifier.Create(n),[..args]);
    private static Formula Apply(Formula f,Formula x)=>new Formula.Apply(f,[x]);
    private static Formula ForAll(Formula.BoundVariable[] v,Formula body)=>new Formula.BindMany(FormulaQuantifier.ForAll,[..v],body);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Le(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThanOrEqual,b);
    private static Formula Lt(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThan,b);
    private static Formula Add(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Add,b);
    private static Formula Sub(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Subtract,b);
    private static Formula Implies(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula All(params Formula[] v)
    {
        Formula r=v[^1];
        for(int i=v.Length-2;i>=0;--i)r=new Formula.Logic(v[i],FormulaLogicOperator.And,r);
        return r;
    }
}
