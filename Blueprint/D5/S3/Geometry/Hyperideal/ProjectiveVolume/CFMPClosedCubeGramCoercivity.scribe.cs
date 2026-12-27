using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPClosedCubeGramCoercivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Universal sum-zero coercivity on the original six-edge cosine cube.",
        H("Closed-cube Gram quadratic form"),
        Blocks(
            Paragraph(Text("The scalar direction vector is (a,b,c,d) with sum zero. The six independent offsets or raw cosine coordinates use the complete edge order (12,13,14,23,24,34), all actual pairs of four vertices. The statements use these original four coordinates and retain all six mixed terms. No spectral bound is assumed.")),
            Node("sum-zero-offset-coercivity","Independent bounded offsets on the sum-zero hyperplane","sum_zero_gram_coercivity",
                Statement(false),
                "Each of the 16 coordinate sign patterns is proved. Opposite-sign pair products contribute a nonpositive offset term, same-sign products are bounded using the upper offset k. For a two-plus-two partition complete the two squares of same-sign differences; for a three-plus-one partition substitute the sum-zero equation; all-same signs force each scalar to vanish. The proof expands the full quadratic expression over reals."),
            Node("actual-cosine-cube-quadratic","Original Gram quadratic lower bound on sum-zero directions","closed_cube_gram_quadratic",
                Statement(true),
                "Put each offset equal to x_ij minus one, take k=B minus one, then substitute into the preceding theorem. The zero sum implies the unit-cosine quadratic is twice the sum of coordinate squares, by squaring that sum. This is the algebraic coercivity assertion of Lemma 2.2 in CFMP_CLOSED_CUBE_STIFFNESS_AND_TARGET_INVERSE.md, before the separate min-max and determinant/inverse spectral consequences."))));

    private static DocumentBlock Node(string id,string title,string decl,Formula statement,string proof)=>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+decl),H(title),
            StatementSource.FromAuthor(F.Disp(statement)),AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),DescribeRole.Theorem);

    private static Formula Statement(bool raw)
    {
        string[] vn=["a","b","c","d"];
        string[] en=raw?["x12","x13","x14","x23","x24","x34"]:["p","q","r","s","t","u"];
        var v=vn.Select(F.Id).ToArray(); var e=en.Select(F.Id).ToArray(); var k=F.Id(raw?"B":"k");
        var zero=F.D(0);var one=F.D(1);var two=F.D(2);var three=F.D(3);
        var norm=v.Select(x=>Mul(x,x)).Aggregate(Add);
        var es=Add(Add(Add(Mul(Mul(e[0],v[0]),v[1]),Mul(Mul(e[1],v[0]),v[2])),Add(Mul(Mul(e[2],v[0]),v[3]),Mul(Mul(e[3],v[1]),v[2]))),Add(Mul(Mul(e[4],v[1]),v[3]),Mul(Mul(e[5],v[2]),v[3])));
        var premises=And([Eq(v.Aggregate(Add),zero),Le(raw?one:zero,k),..e.Select(x=>And(Le(raw?one:zero,x),Le(x,k)))]);
        var lhs=Mul(Sub(raw?three:two,k),norm);
        var rhs=Sub(raw?norm:Mul(two,norm),Mul(two,es));
        return All([..vn.Select(n=>Var(n,F.Id("Real"))),Var(raw?"B":"k",F.Id("Real")),..en.Select(n=>Var(n,F.Id("Real")))],Imp(premises,Le(lhs,rhs)));
    }
    private static Formula.BoundVariable Var(string name,Formula type)=>new Formula.BoundVariable(FormulaIdentifier.Create(name),type);
    private static Formula All(Formula.BoundVariable[] vars,Formula b)=>new Formula.BindMany(FormulaQuantifier.ForAll,[..vars],b);
    private static Formula And(params Formula[] a)=>a.Aggregate((x,y)=>new Formula.Logic(x,FormulaLogicOperator.And,y));
    private static Formula Imp(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Le(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThanOrEqual,b);
    private static Formula Mul(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Multiply,b);
    private static Formula Add(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Add,b);
    private static Formula Sub(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Subtract,b);
}
