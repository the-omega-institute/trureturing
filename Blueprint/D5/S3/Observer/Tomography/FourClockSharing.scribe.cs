using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class FourClockSharingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Tomography/FourClockSharing.";

    private static Formula Bind(FormulaQuantifier q, string name, string domain, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), Id(domain), body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Statement()
    {
        Formula p=Id("p"), i=Id("i"), m=Id("m"), n=Id("n");
        Formula nonzero=Bind(FormulaQuantifier.ForAll,"i","Colours",
            Ne(Call("weight",p,i),Num(0)));
        Formula unequal=new Formula.Logic(Ne(Call("weight",p,Num(0)),Call("weight",p,Num(1))),
            FormulaLogicOperator.Or,Ne(Call("weight",p,Num(0)),Call("weight",p,Num(2))));
        Formula injective=Bind(FormulaQuantifier.ForAll,"m","Mixtures",Bind(FormulaQuantifier.ForAll,"n","Mixtures",
            new Formula.Logic(Equal(Call("wordLaw",p,m),Call("wordLaw",p,n)),FormulaLogicOperator.Implies,Equal(m,n))));
        Formula kernel=Id("uniformKernel"), uniform=Id("uniform"), zero=Id("zero");
        Formula obstruction=And(Ne(kernel,zero),Equal(Call("wordLaw",uniform,kernel),Call("wordLaw",uniform,zero)));
        return Bind(FormulaQuantifier.ForAll,"p","Palettes",new Formula.Logic(And(nonzero,unequal),
            FormulaLogicOperator.Implies,And(injective,obstruction)));
    }

    private static DocumentBlock.Describe Definition(string name, string id, string title, string content) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(content))),DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-colour palette with nonzero, nonconstant weights resolves a hidden mixture of the fifteen sharing partitions of four labelled slots.",
        H("Recovering four-slot sharing from three calibrated colours"), Blocks(
            Definition("likelihood","conditional","One independent draw per block","A partition specifies which of the four ordered slots share a draw. For a given word, check that all slots of each block have the same colour and multiply one colour weight per block. A word that disagrees within any block has conditional weight zero."),
            Definition("wordLaw","observed","The table of ordered words","Multiply the conditional word weight of each of the fifteen partitions by its mixture coefficient, and sum. Each of the 81 ordered four-letter words has one entry. Real coefficients allow one to compare two probability mixtures by subtraction."),
            Definition("uniformKernel","obstruction","A signed change at uniform calibration","Assign 81 to the partition with four singleton blocks. Assign −27 to each partition with one pair, 9 to each partition with two pairs, 18 to each partition with a triple, and −18 to the one-block partition. Its positive and negative masses each sum to 180."),
            Describe.Lean(DescribeId.Create("identification"),DeclarationHandle.Create(Prefix+"calibrated_sharing"),
                H("Identification and the uniform obstruction"),StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Take three nonzero real colour weights a,b,c with at least two distinct values. The ordered-word table uniquely determines the fifteen real coefficients of the hidden sharing mixture. When all three colour weights equal one third, the displayed nonzero signed change has exactly the same table as the zero change. Nonnegative colour weights summing to one and nonnegative normalized mixture coefficients give the probability experiment.")),
                    Paragraph(Text("Write d for the coefficient of four separate slots and s for the partition tying only the first two. Words 0012 and 1102 have weights abc(ad+s) and abc(bd+s). Their difference determines d when a≠b. If a=b, then a≠c and the words 0021 and 2201 instead yield the nonzero factor abc(a−c). For a remaining partition, colour each block differently and examine that word. The surviving columns refine its equality pattern. After the finer weights have been recovered, the diagonal coefficient is the nonzero product of its block colours. Proceed from single pairs to double pairs and triples, then to the one-block partition.")),
                    Paragraph(Text("At the uniform palette the two normalized parts of the signed change give distinct probability mixtures with identical ordered-word tables. For the clock experiment let E be the one-slot matrix of known conditional feature means with one column per colour. For every ordered latent word w of positive probability and every tuple of feature indices j, assume that the conditional fourth product moment E[∏ₛ fⱼₛ(Xₛ) | C=w] equals ∏ₛ E[jₛ,wₛ]. Each factor uses the calibrated mean for the feature at the same slot and that slot’s own colour. Conditional independence of the four emissions given the full word is sufficient when each slot’s mean conditional on the entire latent word depends only on its own colour through E. Averaging the product formula over the latent word gives the fourth tensor power of E applied to the latent word table. If E has full column rank, applying a left inverse in every slot recovers that table. Its numerical spectral calibration is documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7295680472."))),
                DescribeRole.Theorem))));
}
