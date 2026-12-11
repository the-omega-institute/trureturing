using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class SourceSquareMomentObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five complete arcsine square moments exclude three distinct sources in the original eight-digit box.",
        H("An original-source moment obstruction"),
        Blocks(
            Paragraph(Text("For n≥0 put μ(n)=binomial(2n,n)/4^n. For x:Fin8→Int define "
                + "F_r(x)=sum over all ordered i,j in Fin8 of x_i x_j μ(i+j+r), r in Fin5. "
                + "These are the square moments for the arcsine measure dt/(π sqrt(t(1−t))) on (0,1). "
                + "Every coefficient, including both endpoint coefficients, lies in [0,255].")),
            Describe.Lean(
                DescribeId.Create("eight-digit-square-moment-no-triple"),
                DeclarationHandle.Create("D5/S3/Weil/Separator/SourceSquareMomentObstruction.result"),
                H("Every common fiber contains at most two sources"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The existential assertion requires three pairwise distinct original "
                        + "integer vectors x,y,z, every coefficient in [0,255], and all five equalities "
                        + "F_r(x)=F_r(y)=F_r(z). The theorem negates precisely this assertion. "
                        + "It assumes neither RH nor GRH and does not use either theorem.")),
                    Paragraph(Text("For each actual pair put b=y−x and h=x+y. The full square "
                        + "expansion gives five equations sum over j,l of b_j h_l μ(j+l+r)=0. "
                        + "The same pair gives 0≤h_l≤510 and |b_l|≤min(255,h_l). These source "
                        + "relations are simultaneous, including coordinate faces where h_l=0.")),
                    Paragraph(Text("Use q(n)=4^18 μ(n) for 0≤n≤18 and the original moment rows "
                        + "ν_r,j=sum_l h_l q(r+j+l). Write U_j=1, V_j=j, L_j=binomial(j,2). "
                        + "The eight-dimensional augmented matrices have constant rows "
                        + "(e3,e5,e7), (U,e4,e6), and (V,U,L), followed in every case by the "
                        + "same five original moment rows. Their complete dual polynomial "
                        + "identities retain every source coordinate. The value and derivative "
                        + "denominators have strictly positive coefficients on all 792 "
                        + "homogeneous degree-five monomials.")),
                    Paragraph(Text("The complete nonnegative allocations give |sum b_j|≤99/100 "
                        + "and, after sum b_j=0, |sum j b_j|≤199/100. Every source term uses "
                        + "either |b_j|≤255 or the factor-preserving bounds |b_j|≤h_j and "
                        + "h_i≤510. There is no division by h_i. The rational weights have "
                        + "common denominators 2^18 and 2^9. Their exact slack polynomials "
                        + "have nonnegative integer coefficients, and the proof checks the "
                        + "complete identities. Integrality gives sum b_j=0 and first-jet "
                        + "difference in {−1,0,1}.")),
                    Paragraph(Text("If the first two jets vanish, the third augmented matrix "
                        + "gives Q b5=T sum binomial(j,2)b_j, where Q>0 and 36736Q≤143T. "
                        + "Since |b5|≤255 and 255·143<36736, the integer second jet is zero. "
                        + "The remaining kernel is killed by eight explicit positive square "
                        + "decompositions for the complete third-difference moment Gram "
                        + "matrices. This also covers vanishing leading coefficients. "
                        + "Three first jets that are pairwise less than two apart cannot "
                        + "be distinct integers. The equal-jet pair is therefore the same "
                        + "original source, contradicting the asserted triple.")),
                    Paragraph(Text("This is a bounded eight-digit obstruction. It does not "
                        + "assert injectivity, existence of a two-element fiber, a growing-degree "
                        + "avoiding supplier, an improved native asymptotic exponent, or positivity "
                        + "of the complete Weil quadratic form. The original native map, coset, "
                        + "twists, nonwrapping, radix LM, cap 324s and both signed second-scale "
                        + "remainder terms retain their separate obligations. The moment and "
                        + "determinant methods are classical; no literature originality is claimed."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        Formula x=F.Id("x"),y=F.Id("y"),z=F.Id("z"),r=F.Id("r"),i=F.Id("i");
        Formula fin8=Call("Fin",D(8)),fin5=Call("Fin",D(5));
        Formula domain=new Formula.TypeArrow(fin8,F.Id("Int"));
        Formula moments=ForAll([Bound("r",fin5)],All(
            Eq(Call("F",x,r),Call("F",y,r)),Eq(Call("F",y,r),Call("F",z,r))));
        Formula collision=new Formula.BindMany(FormulaQuantifier.Exists,
            [Bound("x",domain),Bound("y",domain),Bound("z",domain)],
            All(Box(x,i,fin8),Box(y,i,fin8),Box(z,i,fin8),Ne(x,y),Ne(y,z),Ne(x,z),moments));
        return Disp(Implies(collision,F.Id("False")));
    }
    private static Formula Box(Formula x,Formula i,Formula fin8)=>ForAll([Bound("i",fin8)],
        All(Le(D(0),new Formula.Apply(x,[i])),Le(new Formula.Apply(x,[i]),D(255))));
    private static Formula.BoundVariable Bound(string n,Formula t)=>new(FormulaIdentifier.Create(n),t);
    private static Formula Call(string n,params Formula[] a)=>new Formula.FunctionCall(FormulaIdentifier.Create(n),[..a]);
    private static Formula ForAll(Formula.BoundVariable[] v,Formula b)=>new Formula.BindMany(FormulaQuantifier.ForAll,[..v],b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Ne(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.NotEqual,b);
    private static Formula Le(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThanOrEqual,b);
    private static Formula Implies(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula All(params Formula[] v)
    {
        Formula r=v[^1];
        for(int i=v.Length-2;i>=0;--i)r=new Formula.Logic(v[i],FormulaLogicOperator.And,r);
        return r;
    }
}
