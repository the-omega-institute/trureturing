using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzAddressSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.";
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll,FormulaIdentifier.Create(name),Id("Gate"),body);
    private static Formula Exists(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists,FormulaIdentifier.Create(name),Id("Gate"),body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a,FormulaRelationOperator.NotEqual,b);
    private static Formula Reading(Formula a, Formula b) => Call("cross",a,b);
    private static Formula Dot(Formula a, Formula b) => Call("dot",a,b);
    private static Formula Statement()
    {
        Formula s=Id("s"), t=Id("t"), a=Id("a"), b=Id("b"), u=Id("directInput"), v=Id("brokenInput");
        Formula gap=new Formula.Fraction(Num(5),Num(162));
        Formula zero=new Formula.Logic(Equal(Reading(s,t),Num(0)),FormulaLogicOperator.Iff,Equal(s,t));
        Formula lower=new Formula.Logic(Ne(s,t),FormulaLogicOperator.Implies,
            new Formula.Relation(gap,FormulaRelationOperator.LessThanOrEqual,new Formula.Absolute(Reading(s,t))));
        Formula exact=Exists("a",Exists("b",And(Ne(a,b),Equal(new Formula.Absolute(Reading(a,b)),gap))));
        Formula frame=And(Equal(Dot(u,u),Num(1)),And(Equal(Dot(v,v),Num(1)),Equal(Dot(u,v),Num(0))));
        return All("s",All("t",And(zero,And(lower,And(exact,frame)))));
    }
    private static DocumentBlock.Describe Definition(string name,string id,string title,string text) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),DescribeRole.Definition);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a fixed orthonormal pair of rational unit inputs with denominator nine, one cross-route scalar product detects equality of the two bilateral Hurwitz addresses.",
        H("A calibrated comparison of bilateral Hurwitz addresses"),Blocks(
            Definition("directInput","first","First calibrated input","In the ordered real, i, j, k coordinates the first input is (2,−6,−5,−4)/9."),
            Definition("brokenInput","second","Second calibrated input","In the same frame the second input is (5,6,−2,−4)/9."),
            Definition("dot","scalar","Euclidean scalar product","The scalar product is the sum of products of corresponding real quaternion coordinates."),
            Definition("cross","probe","Cross-route scalar readout","Each address is an ordered pair of sign triples. An input q at address (a,b) becomes unit(a) q star(unit(b)), by the existing one-letter quaternion word action. Take the dot product after applying the first address to the first calibrated input and the second address to the second input."),
            Describe.Lean(DescribeId.Create("separation"),DeclarationHandle.Create(Prefix+"calibrated_address_gap"),
                H("Zero occurs exactly at equal addresses"),StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("There are 64 addresses and 4096 ordered comparisons. The prepared inputs have squared length one and dot product zero. Clearing the input denominator and the two half-unit factors multiplies each output by 36, so the integer dot product is 1296 times the real reading.")),
                    Paragraph(Text("A kernel-checked finite calculation shows that the integer dot product vanishes exactly on the diagonal and otherwise has absolute value at least 40. In the sign order left triple followed by right triple, (−,−,+,−,−,−) paired with (+,−,+,+,−,+) gives −40. Hence 5/162 is the least nonzero absolute real reading for these fixed inputs.")),
                    Paragraph(Text("The comparison uses a common calibrated frame for both preparations and access to the scalar product of the two real outputs. The inputs and the optional separate search over integer frames of smaller radii are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7293385605."))),DescribeRole.Theorem))));
}
