using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class PaletteCovarianceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Tomography/PaletteCovariance.";

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Statement()
    {
        Formula w=Id("w"), left=Id("L"), right=Id("B"), zero=Num(0);
        Formula matrix=Call("contrast",w,left,right);
        Formula sign=new Formula.Bind(FormulaQuantifier.ForAll,FormulaIdentifier.Create("s"),Id("Permutations"),
            new Formula.Relation(Call("completeCoefficient",Id("s")),FormulaRelationOperator.NotEqual,zero));
        return new Formula.Logic(Equal(Call("sum",w),Num(1)),FormulaLogicOperator.Implies,
            And(Equal(Call("det",matrix),zero),And(sign,Equal(Call("alternatingSum",w,left,right),zero))));
    }
    private static DocumentBlock.Describe Definition(string name,string id,string title,string text) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),DescribeRole.Definition);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For k labels and two lists of k slots, the alternating difference between shared and independent preparation has zero expectation for every calibrated pair of observation tables.",
        H("The covariance determinant for a finite palette"),Blocks(
            Definition("mean","mean","A single slot","The response of a slot is a function of the label. Its mean is the sum of the response values multiplied by the palette weights."),
            Definition("shared","shared","One shared label","When two slots take the same label, their joint response is the mean of their pointwise product. For independently emitted outcomes the responses can be the two conditional probabilities of the selected outcomes."),
            Definition("independent","independent","Two independent labels","The joint response for separately drawn labels is the product of the two single-slot means."),
            Definition("contrast","contrast","An observable covariance matrix","Each row indexes a left slot and each column a right slot. The covariance entry is their shared response minus their independent response."),
            Describe.Lean(DescribeId.Create("obstruction"),DeclarationHandle.Create(Prefix+"matching_obstruction"),
                H("The matching contrast vanishes"),StatementSource.FromAuthor(Statement()),AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let I be a finite nonempty index set, used for k labels and for each of the two k-slot lists. Let R be any commutative ring, w a family of weights summing to one, and L,B arbitrary I-by-I response tables with rows indexed by slots. The determinant of the contrast matrix vanishes. Its expansion over permutations σ and subsets S of I also vanishes. The term indexed by σ,S has coefficient sign(σ)(−1)^|S|. For each right slot i outside S it uses the shared response of left slot σ(i) and right slot i; inside S it uses their independent response. Multiply these k factors and sum with the specified coefficients. With S empty the integer coefficient is the nonzero sign of σ.")),
                    Paragraph(Text("The contrast matrix factors as L C Bᵀ, where C has entries Cₐᵦ=δₐᵦwₐ−wₐwᵦ. Its row sums vanish because the weights sum to one. Multiplying its zero response on the constant-one vector by the adjugate shows that det(C) annihilates the same vector. Evaluating at a label gives det(C)=0, even in a coefficient ring with zero divisors. Multiplicativity of determinant and expansion of each shared-minus-independent factor give the identity.")),
                    Paragraph(Text("For probability weights, every summand corresponds to a preparation with disjoint tied pairs and singleton slots. A complete matching occurs only in its own permutation term with S empty, so its signed contribution survives even after equal preparations are combined. When all slot responses are one, each preparation gives one; the signed sum therefore has total mass zero. Its positive and negative parts normalize to distinct mixtures with identical response to every table of conditional emission probabilities. The three-colour six-slot experiment and its numerical four-colour comparison are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7296293276."))),DescribeRole.Theorem))));
}
