using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class CappedWindingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/CappedWinding.";
    private static Formula Divide(Formula a, Formula b) => new Formula.Fraction(a,b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string x, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), domain, body);

    private static Formula Statement()
    {
        var a=Id("A"); var f=Id("f"); var real=Id("R"); var zero=Num(0); var one=Num(1);
        var x=Id("x"); var y=Id("y"); var m=Id("m");
        var half=Divide(a,Num(2)); var k=Call("floor",half); var r=Subtract(half,k);
        var b=Subtract(a,Call("min",Divide(Multiply(Num(4),r),Num(3)),Multiply(Num(4),Subtract(one,r))));
        var cutoff=Divide(Num(3),Num(4));
        Formula Cost(Formula v) => new Formula.Apply(f,[v]);
        Formula Ad(Formula s,Formula t,Formula winding) => Call("Admissible",a,s,t,winding);
        var lower=Imp(Le(r,cutoff),Ad(a,b,k));
        var upper=Imp(Le(cutoff,r),Ad(b,a,Add(k,one)));
        var optimum=All("x",real,All("y",real,All("m",Id("Z"),Imp(Ad(x,y,m),
            Le(Add(Cost(a),Cost(b)),Add(Cost(x),Cost(y)))))));
        var conditions=And(new Formula.Relation(zero,FormulaRelationOperator.LessThan,a),
            Call("AntitoneOn",f,Call("Ioi",zero)));
        return All("A",real,All("f",new Formula.TypeArrow(real,real),
            Imp(conditions,And(lower,And(upper,optimum)))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fractional part of half the cap selects a minimum-cost winding in a two-leg wrapped gyroscope.",
        H("Optimal winding with a cap on the two half-means"), Blocks(
            Describe.Lean(DescribeId.Create("admissible"), DeclarationHandle.Create(Prefix+"Admissible"),
                H("Admissible half-means"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both half-means x and y are positive and at most A. " +
                    "The integer winding m satisfies 3y-x=4m."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("optimum"), DeclarationHandle.Create(Prefix+"capped_winding_optimum"),
                H("Attained minimum over all integer winding sectors"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write k for the floor of A/2 and r for its fractional part. " +
                        "For m at most k, the winding equation and x at most A force y at most A-4r/3. " +
                        "For m at least k+1, the other cap instead forces x at most A-4(1-r). " +
                        "Every feasible pair therefore has one coordinate at most the better of the two smaller-coordinate bounds.")),
                    Paragraph(Text("The winning pair has one coordinate at A. Below the switch it uses winding k, " +
                        "above the switch it uses winding k+1, and at r=3/4 both pairs qualify. " +
                        "Its smaller coordinate is positive because the lower-sector candidate is always positive. " +
                        "Applying the nonincreasing cost separately in the two coordinates gives the global minimum. " +
                        "A cost with a flat interval may admit additional minimizers.")),
                    Paragraph(Text("For the S arc and outer semicircle, assume both travelers follow the same speed law " +
                        "at corresponding arclengths. With constant cruises on the two halves, the coordinate time " +
                        "is the half-length times the sum of the physical costs at the half-means. For a varying " +
                        "speed, convexity of the physical cost gives this expression as a Jensen lower bound. " +
                        "Attainment by smooth motion depends on the permitted start and stop controls. " +
                        "See Quantum Geometry, Section 38.18.2, for the transport and time derivations."))), DescribeRole.Theorem))));
}
