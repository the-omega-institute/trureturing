using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class PaletteCovarianceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Tomography/PaletteCovariance.";

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Statement()
    {
        Formula p = Id("p"), a = Call("first", p), b = Call("second", p);
        Formula distinct = new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
        Formula witnesses = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("p"), Call("MixturePairs",Id("I")),
            And(Call("IsProbability",a), And(Call("IsProbability",b), And(distinct,Equal(Call("contrastProfile",p),Num(0))))));
        return new Formula.Bind(FormulaQuantifier.ForAll,FormulaIdentifier.Create("I"),Id("FiniteNonemptySets"),witnesses);
    }
    private static DocumentBlock.Describe Definition(string name,string id,string title,string text) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),DescribeRole.Definition);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each finite nonempty set of k labels, two distinct probability mixtures on the partial matchings of k left slots and k right slots have identical joint readings for every normalized palette on that label set and every pair of slot response tables.",
        H("Indistinguishable probability mixtures on partial matchings"), Blocks(
            Definition("matchingKey","matching","Encoding the tied pairs and singletons","Use two labelled lists of k slots. A permutation and a subset specify the experiment. A right slot outside the subset shares one draw with the left slot selected by the permutation. For a right slot inside the subset both endpoints draw independently. The key keeps the partner of each tied right slot and the set of independently prepared left slots."),
            Definition("Preparation","sample","The finite preparation space","A preparation is a key realized by some permutation and some subset. Different completions of a partial matching give the same preparation whenever their tied pairs and their unmatched slots agree."),
            Definition("response","response","One prepared joint response","Multiply one shared-label moment for each tied pair and one single-slot mean for each unmatched left or right slot. These products depend only on the labelled partial matching."),
            Definition("IsProbability","probability","Probability weights on preparations","Every preparation has a nonnegative mass, and the sum of these masses is one."),
            Definition("reading","reading","The observed reading","Form a mixture by taking the preparation-weighted sum of the individual responses."),
            Definition("contrastProfile","equivalence","The difference across all calibrations","At each real palette with total weight one and each pair of response tables, subtract the second mixture reading from the first. The two mixture laws have the same joint response in every experiment exactly when this whole profile is zero."),
            Describe.Lean(DescribeId.Create("obstruction"),DeclarationHandle.Create(Prefix+"matching_obstruction"),
                H("Two distinct preparation laws have the same observable response"),StatementSource.FromAuthor(Statement()),AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every finite nonempty label set I, take |I| left slots and |I| right slots. There exist distinct probability distributions on their partial matchings whose joint responses agree for every normalized palette on I and every pair of response tables. The two distributions are chosen before the palette or tables. Taking the responses to be indicator probabilities yields identical observed outcome laws, under independent draws across prepared blocks and conditionally independent emissions given the labels.")),
                    Paragraph(Text("For each left-right pair subtract the product of its two means from its shared-label moment. This covariance matrix factors through the palette matrix with entries δₐᵦwₐ−wₐwᵦ, whose row sums vanish. Its all-ones null vector gives determinant zero. Expand the determinant by permutations and expand each product by the subsets of independent slots. The signed sum of preparation responses therefore vanishes for every calibration.")),
                    Paragraph(Text("Sum the signed coefficients of all terms representing the same partial matching to get d(t). The complete identity matching has only one completion. Its empty subset and identity permutation give coefficient 1. Giving every slot response one shows that the sum of d over actual preparations is zero. Set Z equal to the sum of |d(t)|. The complete matching makes Z positive. The masses (|d(t)|+d(t))/Z and |d(t)|/Z are nonnegative and sum to one. At the complete identity matching their masses are 2/Z and 1/Z. Their readings differ by the signed response divided by Z, which vanishes for all calibrated tables.")),
                    Paragraph(Text("The finite nonempty palette is used for both lists of slot indices and for the colour law. For a single label, the tied and independent preparations already give the same reading. With more than one label individual preparations can differ in their readings, while the two constructed mixture laws still give the same observations. The three-colour six-slot experiment and its four-colour comparison are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7296293276."))),
                DescribeRole.Theorem))));
}
