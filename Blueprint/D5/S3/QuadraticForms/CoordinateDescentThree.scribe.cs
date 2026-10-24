using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class CoordinateDescentThreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/sunluoye2020projectionamgm");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three unit basis columns satisfy the structured projection AM-GM inequality.",
        H("Three scalar coordinate projections"),
        Blocks(Describe.Lean(DescribeId.Create("three-coordinate-amgm"),
            DeclarationHandle.Create("D5/S3/QuadraticForms/CoordinateDescentThree.result"),
            H("Uniform inequality for a unit-vector basis"),
            StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Let a₀,a₁,a₂ be unit vectors forming a basis of the real three-dimensional space, and let A have these vectors as its columns. Set Pᵢ=I−aᵢaᵢᵀ. The arithmetic mean is M=(P₀+P₁+P₂)/3. The symmetrized product G averages all six permutation products, with the first update acting at the rightmost factor. Then M³−G is positive semidefinite.")),
                Paragraph(Text("Write the Gram matrix as C=[[1,x,y],[x,1,z],[y,z,1]]. Its determinant δ=1+2xyz−x²−y²−z² is strictly positive, and x²,y²,z²≤1. Specializing the ordered-product identity of Sun, Luo, and Ye, Claim 4.1, and expanding the cubic mean gives M³−G=A(B/54)Aᵀ. Here B has diagonal entries 16−2(x²+y²), 16−2(x²+z²), 16−2(y²+z²), and upper off-diagonal entries −13x+7yz, −13y+7xz, −13z+7xy.")),
                Paragraph(Text("The first leading minor of B is at least 12. With X=x², Y=y² and Z=z², the second leading minor is 27+(1−X)(138−4X)+4X(Y+Z)+59(Y+Z)−45YZ+91δ. Each term after 27 is nonnegative, since 59(Y+Z)−45YZ=45Y(1−Z)+14Y+59Z. For the third minor, put p=X+Y+Z, q=xyz, r=XY+XZ+YZ and T=(1−X)(1−Y)(1−Z). The determinant decomposes as det B=(2322+90p)T+δ(1342−154p+1694q−90q²)+36(1−q)(12+11q−5q²). The correlation bounds give −1/2≤q≤1, q²≤1, and p≤1+2q. Thus the middle coefficient is positive and the other two terms are nonnegative. Completing squares with the positive leading minors proves nonnegativity of the quadratic form of B; congruence by A gives the asserted matrix order.")),
                Paragraph(Text("This statement concerns exactly three scalar coordinates. It does not assert the inequality for arbitrary block sizes or for an arbitrary number of scalar coordinates. It also supplies no optimal convergence-rate theorem."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula a=V("a"), i=V("i"), three=Num(3);
        Formula ai=App(a,i);
        Formula projections=Lambda("i", Fin(three),
            Sub(Seq(Open,Num(1),Colon,Call("Matrix",Fin(three),Fin(three),Real()),Close),
                Call("Matrix.vecMulVec",ai,ai)));
        Formula unit=All("i",Fin(three),Eq(Call("dotProduct",ai,ai),Num(1)));
        Formula independent=Call("LinearIndependent",Real(),a);
        Formula conclusion=Call("Matrix.PosSemidef",
            Sub(new Formula.Power(Call("meanProj",projections),three),Call("symProd",projections)));
        return Disp(All("a",Arrow(Fin(three),Arrow(Fin(three),Real())),
            Imp(unit,Imp(independent,conclusion))));
    }

    private static Formula V(string name)=>F.Id(name);
    private static Formula Real()=>Seq(Mathbb,Grp(V("R")));
    private static Formula Fin(Formula n)=>Call("Fin",n);
    private static Formula Arrow(Formula a,Formula b)=>Seq(a,To,Sp,b);
    private static Formula All(string name,Formula type,Formula body)=>
        Seq(Forall,Sp,Open,V(name),Colon,type,Close,Comma,Sp,body);
    private static Formula Lambda(string name,Formula type,Formula body)=>
        Seq(V("fun"),Sp,Open,V(name),Colon,type,Close,Sp,Mapsto,Sp,body);
    private static Formula App(Formula f,Formula x)=>Seq(f,Open,x,Close);
    private static Formula Call(string name,params Formula[] args)=>new Formula.Apply(
        name.Contains('.') ? Seq(Operatorname,Grp(V(name.Split('.')[0]),Dot,V(name.Split('.')[1]))) : V(name),[..args]);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Imp(Formula a,Formula b)=>new Formula.Logic(
        Seq(Open,a,Close),FormulaLogicOperator.Implies,Seq(Open,b,Close));
    private static Formula Sub(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Subtract,b);
}
