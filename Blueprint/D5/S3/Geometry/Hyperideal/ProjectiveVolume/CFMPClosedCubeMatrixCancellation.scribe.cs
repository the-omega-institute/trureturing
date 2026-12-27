using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPClosedCubeMatrixCancellationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact denominator cancellation in the normalized inverse Gram differential.",
        H("Normalized inverse Gram pair cancellation"),
        Blocks(
            Paragraph(Text("Let iota be any finite index type with decidable equality and K any field of characteristic zero. G and E are arbitrary square matrices on iota, v is any everywhere nonzero diagonal vector, and G has diagonal one. Write V=diagonal(v), Vi=diagonal(v^{-1}), C=VGV, P=-CEC, W=diagonal(P_ii/(2 C_ii)), Q=GVEVG, and Qd=diagonal(Q_ii). These named matrices are the literal let definitions in the Lean theorem; no symmetry, positivity or derivative estimate is assumed.")),
            Describe.Lean(DescribeId.Create("normalized-inverse-pair-cancellation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeMatrixCancellation.normalized_inverse_cancellation"),
                H("Cancel both normalizing scales exactly"),
                StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Associativity gives P=-VQV. Unit diagonal of G gives C_ii=v_i^2, so W=-diagonal(Q_ii)/2; nonzero v and characteristic zero justify cancellation. Expand diagonal matrix products entrywise and cancel the two inverse diagonal factors. The exact resulting expression contains no reciprocal of a small Gram inverse diagonal. This is the algebraic cancellation in Lemma 4.1 of CFMP_CLOSED_CUBE_STIFFNESS_AND_TARGET_INVERSE.md. The derivative identification and operator/Frobenius norm estimates are separate written arguments."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var ii=F.Id("iota"); var k=F.Id("K"); var g=F.Id("G"); var e=F.Id("E");var v=F.Id("v");var i=F.Id("i");
        var mat=Call("Matrix",ii,ii,k); var fun=Call("Function",ii,k);
        var prem=And(All([Var("i",ii)],Ne(Call("value",v,i),F.D(0))),All([Var("i",ii)],Eq(Call("entry",g,i,i),F.D(1))));
        var V=Call("V",v);var Vi=Call("Vi",v);var P=Call("P",g,e,v);var W=Call("W",g,e,v);var C=Call("C",g,v);
        var Q=Call("Q",g,e,v);var Qd=Call("Qd",g,e,v);
        var lhs=Mul(Mul(Vi,Sub(Sub(P,Mul(W,C)),Mul(C,W))),Vi);
        var rhs=Add(Sub(F.D(0),Q),Mul(new Formula.Fraction(F.D(1),F.D(2)),Add(Mul(Qd,g),Mul(g,Qd))));
        return All([Var("G",mat),Var("E",mat),Var("v",fun)],Imp(prem,Eq(lhs,rhs)));
    }
    private static Formula.BoundVariable Var(string name,Formula type)=>new Formula.BoundVariable(FormulaIdentifier.Create(name),type);
    private static Formula All(Formula.BoundVariable[] vars,Formula b)=>new Formula.BindMany(FormulaQuantifier.ForAll,[..vars],b);
    private static Formula Call(string n,params Formula[] a)=>new Formula.Apply(F.Id(n),[..a]);
    private static Formula And(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Imp(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Ne(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.NotEqual,b);
    private static Formula Mul(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Multiply,b);
    private static Formula Add(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Add,b);
    private static Formula Sub(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Subtract,b);
}
