using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class NativeTriangleMajorantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strict triangular crossing gives the sharp cost and scale stability of a native source majorant.",
        H("Positive majorants of a square-repaired source"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tail-cost"),
                DeclarationHandle.Create("D5/S3/Weil/Separator/NativeTriangleMajorant.tailCost"),
                H("The exact cost beyond a fixed head"),
                StatementSource.FromAuthor(CostStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative weights w, a head N, and a positive real scale z, "
                    + "write T_z(n)=max(1/n-1/z,0) and S_N(z)=sum over n>N of w(n)T_z(n). "
                    + "Every term with n≥z is zero, so each cost is a finite sum. "
                    + "No global summability assumption on w is required. A finite mixture has "
                    + "value V(n)=sum a_i T_{z_i}(n) and cost C=sum a_i S_N(z_i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("native-majorant-cost-stability"),
                DeclarationHandle.Create("D5/S3/Weil/Separator/NativeTriangleMajorant.native_majorant_cost_stability"),
                H("A contact scale and a quantitative excess cost"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let 1≤N, with p prime. Set A=sum over N<n<r of w(n)/n "
                        + "and D=sum over the same addresses of w(n). Assume the strict crossing "
                        + "D-pA<0<D-pA+w(r)(1-p/r). This crossing forces N<p<r. In the displayed statement B denotes D, T denotes theta, U denotes mu, and K denotes kappa. Define theta=-(D-pA)/(w(r)(1-p/r)), "
                        + "mu=p(A+theta w(r)/r), and kappa=min(theta,1-theta). "
                        + "Then w(r), mu and kappa are positive, and 0<theta<1.")),
                    Paragraph(Text("For z>p, linearizing all hinges below r and using theta times "
                        + "the affine part of the r hinge gives S_N(z)≥mu T_z(p) "
                        + "+w(r) kappa |1/z-1/r|. The omitted terms are nonnegative: "
                        + "hinge deficits below r and newly activated addresses above r. "
                        + "The r hinge contributes w(r) theta(1/z-1/r) for p<z≤r and "
                        + "w(r)(1-theta)(1/r-1/z) for z≥r. At z=r all residual terms vanish. "
                        + "For 0<z≤p, T_z(p)=0 and S_N(z)≥0.")),
                    Paragraph(Text("The same genuine even, real, nonnegative smooth compact source f "
                        + "has native weight m/p at p² and zero at every other integer n≥2, "
                        + "for some m>0. For integer n≥2, its complete square repair is m/p at p and p², "
                        + "and zero elsewhere. The original ordinary Weil prime term is "
                        + "2 log(p)m/p. This retains both signed logarithmic orientations. "
                        + "If w(p)>0 and w(p²)=0, majorizing the repaired source on the "
                        + "positive weighted support beyond N is exactly V(p)≥m/p.")),
                    Paragraph(Text("Summing the column inequality gives C≥mu V(p)+w(r) kappa "
                        + "sum over z_i>p of a_i |1/z_i-1/r|. Therefore every feasible positive "
                        + "mixture has cost at least mu m/p. The single scale r with coefficient "
                        + "(m/p)/T_r(p)>0 attains that value. Any optimal feasible mixture "
                        + "saturates V(p)=m/p, and every positive coefficient contributing at p "
                        + "has scale r. Zero-cost ineffective columns may remain. "
                        + "The statement supplies a conditional finite-crossing certificate; "
                        + "it does not prove arithmetic crossing existence, the source mass identity, "
                        + "or positivity of the complete Weil quadratic form."))),
                DescribeRole.Theorem)), []));

    private static Formula CostStatement()
    {
        Formula w=F.Id("w"),N=F.Id("N"),z=F.Id("z"),n=F.Id("n");
        return Disp(ForAll([Bound("w",Call("Function",Call("Nat"),Call("Real"))),
            Bound("N",Call("Nat")),Bound("z",Call("Real"))],
            Eq(Call("tailCost",w,N,z),Call("tsum",Lam(n,Call("ite",Lt(N,n),
                Mul(Apply(w,n),Triangle(z,n)),D(0)))))));
    }
    private static Formula Statement()
    {
        Formula w=F.Id("w"),N=F.Id("N"),p=F.Id("p"),r=F.Id("r"),n=F.Id("n"),
            x=F.Id("x"),f=F.Id("f"),m=F.Id("m"),A=F.Id("A"),B=F.Id("B"),
            T=F.Id("T"),U=F.Id("U"),K=F.Id("K"),k=F.Id("k"),
            a=F.Id("a"),z=F.Id("z"),i=F.Id("i"),b=F.Id("b");
        Formula nat=Call("Nat"),real=Call("Real"),realSequence=Call("Function",nat,real);
        Formula pSquare=new Formula.Power(p,D(2)),mass=Div(m,p),
            interval=Call("Icc",Add(N,D(1)),Sub(r,D(1))),
            sumA=Call("sum",interval,Lam(n,Div(Apply(w,n),n))),
            sumB=Call("sum",interval,Lam(n,Apply(w,n))),
            crossing=Sub(B,Mul(p,A)),
            theta=Div(Sub(D(0),crossing),Mul(Apply(w,r),Sub(D(1),Div(p,r)))),
            mu=Mul(p,Add(A,Div(Mul(T,Apply(w,r)),r)));
        Formula parameters=All(
            ForAll([Bound("n",nat)],Le(D(0),Apply(w,n))),Le(D(1),N),Call("Prime",p),
            Lt(D(0),Apply(w,p)),Eq(Apply(w,pSquare),D(0)),
            Eq(A,sumA),Eq(B,sumB),Lt(crossing,D(0)),
            Lt(D(0),Add(crossing,Mul(Apply(w,r),Sub(D(1),Div(p,r))))),
            Eq(T,theta),Eq(U,mu),Eq(K,Call("min",T,Sub(D(1),T))));
        Formula source=ForAll([Bound("x",real)],All(Eq(Call("im",Apply(f,x)),D(0)),
            Le(D(0),Call("re",Apply(f,x)))));
        Formula sample=ForAll([Bound("n",nat)],Implies(Le(D(2),n),
            Eq(Call("nativePrimeWeight",f,n),Call("ite",Eq(n,pSquare),mass,D(0)))));
        Formula repair=ForAll([Bound("n",nat)],Implies(Le(D(2),n),
            Eq(Call("squareRepair",f,n),Add(Call("ite",Eq(n,pSquare),mass,D(0)),
                Call("ite",Eq(n,p),mass,D(0))))));
        Formula coeffs=ForAll([Bound("i",Call("Fin",k))],Le(D(0),Apply(a,i))),
            scales=ForAll([Bound("i",Call("Fin",k))],Lt(D(0),Apply(z,i))),
            value=Call("triangleMixture",a,z,p),
            cost=Call("sum",Call("univ"),Lam(i,Mul(Apply(a,i),Call("tailCost",w,N,Apply(z,i))))),
            distance=Call("sum",Call("univ"),Lam(i,Call("ite",Lt(p,Apply(z,i)),
                Mul(Apply(a,i),Call("abs",Sub(Inv(Apply(z,i)),Inv(r)))),D(0))));
        Formula coverage=ForAll([Bound("n",nat)],Implies(Lt(N,n),Implies(Lt(D(0),Apply(w,n)),
            Le(Call("squareRepair",f,n),Call("triangleMixture",a,z,n)))));
        Formula majorization=Mixtures(k,a,z,coeffs,scales,
            new Formula.Logic(coverage,FormulaLogicOperator.Iff,Le(mass,value)));
        Formula bound=Mixtures(k,a,z,coeffs,scales,
            Le(Add(Mul(U,value),Mul(Mul(Apply(w,r),K),distance)),cost));
        Formula effective=ForAll([Bound("i",Call("Fin",k))],Implies(Lt(D(0),Apply(a,i)),
            Implies(Lt(p,Apply(z,i)),Eq(Apply(z,i),r))));
        Formula rigidity=Mixtures(k,a,z,coeffs,scales,Implies(Le(mass,value),
            Implies(Eq(cost,Mul(U,mass)),All(Eq(value,mass),effective))));
        Formula attainment=new Formula.BindMany(FormulaQuantifier.Exists,[Bound("b",real)],
            All(Lt(D(0),b),Eq(Mul(b,Triangle(r,p)),mass),
                Eq(Mul(b,Call("tailCost",w,N,r)),Mul(U,mass))));
        Formula conclusion=new Formula.BindMany(FormulaQuantifier.Exists,
            [Bound("f",Call("WeilTestFunction")),Bound("m",real)],
            All(Lt(D(0),m),source,sample,repair,
                Eq(Call("re",Call("primeTerm",Call("convolutionSquare",f))),
                    Mul(Mul(D(2),Call("log",p)),mass)),
                Lt(D(0),U),Lt(D(0),K),majorization,bound,rigidity,attainment));
        return Disp(ForAll([Bound("w",realSequence),Bound("N",nat),Bound("p",nat),Bound("r",nat),
            Bound("A",real),Bound("B",real),Bound("T",real),Bound("U",real),Bound("K",real)],
            Implies(parameters,conclusion)));
    }
    private static Formula Mixtures(Formula k,Formula a,Formula z,Formula coeffs,Formula scales,Formula body)
        =>ForAll([Bound("k",Call("Nat")),Bound("a",Call("Function",Call("Fin",k),Call("Real"))),
            Bound("z",Call("Function",Call("Fin",k),Call("Real")))],
            Implies(coeffs,Implies(scales,body)));
    private static Formula Triangle(Formula z,Formula n)=>Call("max",Sub(Inv(n),Inv(z)),D(0));
    private static Formula Inv(Formula x)=>new Formula.Power(x,Sub(D(0),D(1)));
    private static Formula Div(Formula a,Formula b)=>new Formula.Fraction(a,b);
    private static Formula Mul(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Multiply,b);
    private static Formula.BoundVariable Bound(string n,Formula t)=>new(FormulaIdentifier.Create(n),t);
    private static Formula Call(string n,params Formula[] args)=>new Formula.FunctionCall(FormulaIdentifier.Create(n),[..args]);
    private static Formula Apply(Formula f,Formula x)=>new Formula.Apply(f,[x]);
    private static Formula Lam(Formula x,Formula body)=>Seq(Open,x,Sp,Mapsto,Sp,body,Close);
    private static Formula ForAll(Formula.BoundVariable[] v,Formula body)=>new Formula.BindMany(FormulaQuantifier.ForAll,[..v],body);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Le(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThanOrEqual,b);
    private static Formula Lt(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThan,b);
    private static Formula Add(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Add,b);
    private static Formula Sub(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Subtract,b);
    private static Formula Implies(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula All(params Formula[] v)
    {
        Formula result=v[^1];
        for(int i=v.Length-2;i>=0;--i)result=new Formula.Logic(v[i],FormulaLogicOperator.And,result);
        return result;
    }
}
