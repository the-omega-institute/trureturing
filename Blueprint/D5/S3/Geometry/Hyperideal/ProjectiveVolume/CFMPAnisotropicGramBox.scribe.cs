using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPAnisotropicGramBoxDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.";
    private static readonly string[] X = ["a","b","c","d","e","f"];
    private static readonly string[] U = ["A","B","C","D","E","F"];
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact anisotropic downward Gram boxes in the actual original six-cosh coordinate order.",
        H("Anisotropic Gram determinant minimum"),
        Blocks(
            Paragraph(Text("The six nonnegative excess coordinates a,b,c,d,e,f are ordered 12,13,14,34,24,23. Delta is the negative determinant of the actual OriginalCosineDeterminantInterface.gram. pairValue(a,d)=(a+2)(d+2)(4-ad); boxFloor is the minimum of 16 and the three opposite-pair endpoint values. The protected GramDomainContraction radial expansion is related prior algebra.")),
            Node("opposite-grouping","Exact grouped determinant identity","delta_grouped",Grouped(),
                "Expand the actual four-by-four Gram determinant by its first row, then regroup all six excess coordinates into opposite-pair products, their side sums, and the four triangle monomials."),
            Node("anisotropic-gram-box-floor","Exact lower bound throughout an anisotropic box","delta_anisotropic_box_lower",Lower(),
                "Choose a maximal opposite product p. For each other pair product q and sum T, its contribution (8-2q)T-q squared plus the existing mixed 2pT+2pq equals 8T+2(p-q)T+q squared+2(p-q)q, nonnegative without a cap-product premise. Separate concavity of the isolated pair polynomial reduces to its four corners, giving the exact stated box floor for arbitrary nonnegative ceilings."),
            Node("anisotropic-gram-floor-attained","The stated floor is attained in the closed box","box_floor_attained",Attained(),
                "At the all-zero excess corner the determinant reading is sixteen; at each isolated opposite upper endpoint it is the respective pairValue. Whichever of these four numbers is smallest supplies an allowed corner."),
            Node("anisotropic-gram-box-iff","Strict positive determinant on the whole box exactly when the three cap products are strictly below four","anisotropic_box_iff",Iff(),
                "For necessity evaluate each isolated opposite-cap corner. Its two positive factors times four minus the cap product have strictly positive reading. For sufficiency use the determinant lower bound from the maximal opposite-pair comparison; each of the three current opposite products is bounded by its strict cap product. This theorem classifies robust downward Gram boxes and not arbitrary ordinary pointwise metrics."))));

    private static DocumentBlock Node(string id,string title,string decl,Formula statement,string proof)=>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+decl),H(title),
            StatementSource.FromAuthor(F.Disp(statement)),AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),DescribeRole.Theorem);

    private static Formula[] V(string[] names)=>names.Select(F.Id).ToArray();
    private static Formula Grouped()
    {
        var x=V(X); var a=x[0];var b=x[1];var c=x[2];var d=x[3];var e=x[4];var f=x[5];
        var tri=Add(Add(Mul(Mul(a,b),f),Mul(Mul(a,c),e)),Add(Mul(Mul(b,c),d),Mul(Mul(d,e),f)));
        return All(X,Eq(Delta(x),Call("grouped",Mul(a,d),Mul(b,e),Mul(c,f),Add(a,d),Add(b,e),Add(c,f),tri)));
    }
    private static Formula Lower()
    {
        var x=V(X);var u=V(U);
        var premise=And([..x.Select(a=>Le(F.D(0),a)),..Upper(x,u)]);
        return All([..X,..U],Imp(premise,Le(Call("boxFloor",u),Delta(x))));
    }
    private static Formula Attained()
    {
        var x=V(X);var u=V(U);
        var inner=And([..BoundList(x,u),Eq(Delta(x),Call("boxFloor",u))]);
        return All(U,Imp(And(u.Select(a=>Le(F.D(0),a)).ToArray()),Bind(FormulaQuantifier.Exists,X,inner)));
    }
    private static Formula Iff()
    {
        var x=V(X);var u=V(U);
        var bounds=And(BoundList(x,u));
        return All(U,Imp(And(u.Select(a=>Le(F.D(0),a)).ToArray()),
            new Formula.Logic(All(X,Imp(bounds,Lt(F.D(0),Delta(x)))),FormulaLogicOperator.Iff,And(Pairs(u).Select(a=>Lt(a,F.D(4))).ToArray()))));
    }
    private static Formula[] Upper(Formula[] x,Formula[] u)=>[Le(x[0],u[0]),Le(x[1],u[1]),Le(x[2],u[2]),Le(x[3],u[3]),Le(x[4],u[4]),Le(x[5],u[5])];
    private static Formula[] BoundList(Formula[] x,Formula[] u)=>[And(Le(F.D(0),x[0]),Le(x[0],u[0])),And(Le(F.D(0),x[1]),Le(x[1],u[1])),And(Le(F.D(0),x[2]),Le(x[2],u[2])),And(Le(F.D(0),x[3]),Le(x[3],u[3])),And(Le(F.D(0),x[4]),Le(x[4],u[4])),And(Le(F.D(0),x[5]),Le(x[5],u[5]))];
    private static Formula[] Pairs(Formula[] x)=>[Mul(x[0],x[3]),Mul(x[1],x[4]),Mul(x[2],x[5])];
    private static Formula Delta(Formula[] x)=>Call("delta",x.Select(a=>Add(F.D(1),a)).ToArray());
    private static Formula Call(string n,params Formula[] x)=>new Formula.Apply(F.Id(n),[..x]);
    private static Formula All(string[] vars,Formula b)=>Bind(FormulaQuantifier.ForAll,vars,b);
    private static Formula Bind(FormulaQuantifier q,string[] vars,Formula b)=>new Formula.BindMany(q,[..vars.Select(v=>new Formula.BoundVariable(FormulaIdentifier.Create(v),F.Id("Real")))],b);
    private static Formula And(params Formula[] a)=>a.Aggregate((x,y)=>new Formula.Logic(x,FormulaLogicOperator.And,y));
    private static Formula Imp(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.Implies,b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
    private static Formula Le(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThanOrEqual,b);
    private static Formula Lt(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.LessThan,b);
    private static Formula Mul(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Multiply,b);
    private static Formula Add(Formula a,Formula b)=>new Formula.Binary(a,FormulaBinaryOperator.Add,b);
}
