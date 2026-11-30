using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances;

internal sealed class PellRotationSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/PellRotationSeparation.";
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string v, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), domain, body);
    private static Formula Divide(Formula x, Formula y) => new Formula.Fraction(x,y);
    private static Formula Sq(Formula v) => Multiply(v,v);
    private static Formula Tuple(Formula x, Formula y) => F.Seq(F.Open,x,F.Comma,y,F.Close);

    private static Formula Statement()
    {
        Formula D=Id("D"), m=Id("m"), n=Id("n"), c=Id("c"), j=Id("j"), a=Id("a"), b=Id("b");
        Formula d=Id("d"), z=Id("z"), nat=Id("N"), integer=Id("Z"), two=Num(2), one=Num(1);
        Formula mn=Multiply(m,n), bound=Divide(Num(4),Sq(D)), product=Divide(Num(4),mn);
        Formula gap=Call("gap",m,n,c);
        Formula hyp=And(And(Le(m,D),Le(n,D)),And(Call("Odd",mn),Le(Sq(c),Multiply(two,mn))));
        Formula sat=And(Equal(m,D),And(Equal(n,D),Equal(Add(Sq(c),one),Multiply(two,Sq(D)))));
        Formula equality=new Formula.Logic(Equal(gap,bound),FormulaLogicOperator.Iff,sat);
        Formula uniform=All("D",nat,All("m",nat,All("n",nat,All("c",nat,
            Implies(hyp,And(Le(bound,product),And(Le(product,gap),equality)))))));
        Formula twiceProduct=Multiply(two,Multiply(a,b));
        Formula given=And(Equal(Call("pair",j),Tuple(a,b)),And(Equal(d,Add(Sq(a),Sq(b))),
            Equal(z,Subtract(Add(Sq(a),twiceProduct),Sq(b)))));
        Formula unit=Equal(Sq(Subtract(Subtract(Sq(a),twiceProduct),Sq(b))),one);
        Formula turns=Call("frobeniusSq",Call("turn",a,b),Call("turn",Add(a,b),Subtract(a,b)));
        Formula witness=And(Le(Add(j,one),d),And(Call("Odd",d),And(unit,
            And(Equal(Add(Sq(z),one),Multiply(two,Sq(d))),Equal(turns,Divide(Num(4),Sq(d)))))));
        Formula family=All("j",nat,All("a",integer,All("b",integer,All("d",integer,All("z",integer,
            Implies(given,witness))))));
        return And(uniform,family);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A congruence obstruction bounds the normalized rotation gap. An integral recurrence attains the cap bound along an unbounded family of planar rotations.",
        H("Sharp rotation gaps at odd denominator products"),Blocks(
            Describe.Lean(DescribeId.Create("gap"),DeclarationHandle.Create(Prefix+"gap"),H("Arithmetic squared gap"),
                StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For natural denominator factors m,n and scalar magnitude c, the rational squared gap is four times (2mn minus c squared) divided by mn."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("turn"),DeclarationHandle.Create(Prefix+"turn"),H("Gaussian rotation coordinates"),
                StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonzero Gaussian spinor a+bi the cosine and sine of its planar rotation are (a squared minus b squared)/(a squared plus b squared) and 2ab/(a squared plus b squared)."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("distance"),DeclarationHandle.Create(Prefix+"frobeniusSq"),H("Squared Frobenius distance"),
                StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two planar rotation matrices repeat each cosine and sine difference twice in their squared Frobenius distance."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pair"),DeclarationHandle.Create(Prefix+"pair"),H("Silver-ratio coordinate pair"),
                StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Begin at (1,0). Each step sends (a,b) to (2a+b,a)."))),DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cap"),DeclarationHandle.Create(Prefix+"sharp_odd_cap"),H("The cap bound, its equality test and an unbounded attaining family"),
                StatementSource.FromAuthor(Statement()),AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("For odd mn the integer 2mn is two modulo four, while a square is zero or one modulo four. Every admissible nonnegative defect is therefore at least one. Equality in the cap bound requires unit defect and saturation of both denominator factors. This gives the negative Pell equation.")),
                    Paragraph(Text("Along the integral recurrence the determinant of (a,b) and (a+b,a-b) changes sign at each step. Its square stays one. The second spinor has twice the squared norm of the first, and the squared Frobenius distance of their adjoints is four divided by the squared cap. The resulting caps start at 1, 5, 29 and 169.")),
                    Paragraph(Text("The verified arithmetic implication takes the two odd denominator factors and scalar norm constraint as inputs. The explicit witnesses are rotations in one plane. Extending the arithmetic minimum to arbitrary rational three-dimensional rotations also requires the quaternion denominator and factorization arguments."))),DescribeRole.Theorem))));
}
