using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class HurwitzChiralParityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/HurwitzChiralParity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer domain of each left or right Hurwitz half-unit step is the even-sum lattice.",
        H("The integer domain of chiral Hurwitz multiplication"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exact-integer-domain"),
                DeclarationHandle.Create(Module + ".integerOutput_iff_evenSum"),
                H("A chiral step is integral exactly on the even-sum lattice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Modulo two, every coordinate of the doubled product equals the sum of the input coordinates. When the sum is even, dividing all four coordinates by two gives the integer output."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("invariant-domain"),
                DeclarationHandle.Create(Module + ".evenSum_of_integerOutput"),
                H("Every integer output stays in the even-sum lattice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In either chiral multiplication, the four columns of the doubled matrix have pairwise dot product zero and entries of magnitude one. Each pair of columns differs in two signs, so their sums share one even residue modulo four. An even input coordinate sum therefore gives an even output coordinate sum after division by two."))),
                DescribeRole.Theorem))));
}
