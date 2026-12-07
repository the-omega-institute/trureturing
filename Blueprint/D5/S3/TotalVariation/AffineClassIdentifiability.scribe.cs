using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class AffineClassIdentifiabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/AffineClassIdentifiability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When does one hidden class determine which class expectations are identifiable?",
        H("Affine spanning and parity collisions in finite mixture channels"),
        Blocks(
            Paragraph(Text("Each hidden state i carries a natural-number label and a real observation column Cᵢ. A population is any vector of nonnegative weights with sum one. Its observation is the weighted sum of the columns. The book takes i to be a mask, its label to be its cardinality, and the coordinates to describe the observed count law. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7329883825")),
            Paragraph(Text("Suppose every observed column belongs to the affine hull of the columns of one class r. Let I mean that every two populations with equal observations give equal expectations of the label score f. Let K mean f(label(i))=f(r) for every hidden state i. This condition concerns the realized labels.")),
            Describe.Lean(DescribeId.Create("affine-class"),DeclarationHandle.Create(Prefix+"spanning_class"),
                H("A single affinely spanning class"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("I"),Sp,Iff,Sp,F.Id("K")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Subtract the signed affine representation of Cᵢ from the point mass at i. The resulting weights have zero total mass and zero observation. Their positive and negative parts have the same mass. If this mass is positive, normalizing gives two ordinary probability laws with the same observation. A zero common mass forces every signed weight to vanish. Identifiability then sets the score at i equal to an affine average of f(r), which is f(r). Conversely every population has the same expectation of a score constant on realized labels."))),DescribeRole.Theorem),
            Paragraph(Text("Mark each state true or false, for example by even versus odd mask cardinality. Assign nonnegative weights with equal positive total mass on the two sides. Suppose their signed observation sum is zero, using a positive sign on the true side. Let R be the least achievable worst absolute error in estimating the probability of the true side for the two populations constructed from these weights.")),
            Describe.Lean(DescribeId.Create("signed-collision"),DeclarationHandle.Create(Prefix+"signed_collision"),
                H("A balanced signed certificate gives exact two-population risk"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("R"),Sp,Eq,Sp,Frac,Grp(Num(1)),Grp(Num(2))))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Normalize the restricted weights on the two sides by their common mass. The two observations coincide, and their true-side probabilities are one and zero. Every decoder at the common observation has distance at least one half from one of these two endpoints. The constant estimate one half attains the bound. The two hidden label laws have disjoint parity supports when the mark is parity, so any error bound for the total variation of the full label law also controls this binary event. The source verifies affine-rank and positive-weight certificates for specific finite prefixes using interval arithmetic. The kernel statements here give the implications of such certificates for arbitrary finite channels."))),DescribeRole.Theorem))));
}
