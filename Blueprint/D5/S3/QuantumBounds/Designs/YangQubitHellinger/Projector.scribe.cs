using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class ProjectorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var z = F.Id("z");
        var p = Call("symmetricProjector4");
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vectors = new Formula.TypeArrow(Call("FourWord"), complex);
        var statement = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("z"), vectors,
            new Formula.Logic(Equal(Call("mulVec", p, z), z), FormulaLogicOperator.Iff,
                Call("IsSymmetric4", z)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Identify the four-factor average as the orthogonal symmetric projector of trace five.",
            H("The symmetric subspace of four qubit factors"),
            Blocks(Describe.Lean(DescribeId.Create("four-qubit-projector-fixed-space"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_fixed_iff"),
                H("The fixed vectors are exactly the symmetric vectors"), StatementSource.FromAuthor(Disp(statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A vector is symmetric when permuting the positions of any input word leaves its value unchanged. Applying the matrix averages these permuted values. Permuting the input to the average merely reindexes the sum by multiplication in the permutation group, so the image is symmetric. If the vector is already symmetric, the average leaves it fixed.")),
                    Paragraph(Text("The first and second facts together give idempotence. The permutation counts are real and symmetric in the two words, giving Hermiticity. Summing the diagonal over weights zero through four gives trace five. Thus the average is the orthogonal projection used in the normalized fourth design moment."))),
                DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("four-qubit-orthogonal-projection"),
                    DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector.projector_orthogonal_trace"),
                    H("Orthogonal projection of trace five"), StatementSource.FromAuthor(Disp(
                        new Formula.Logic(Call("IsHermitian", p), FormulaLogicOperator.And,
                            new Formula.Logic(Equal(Multiply(p, p), p), FormulaLogicOperator.And,
                                Equal(Call("trace", p), D(5)))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The average is Hermitian and idempotent. Its diagonal sums to five, which is the dimension of the fixed space."))),
                    DescribeRole.Theorem))));
    }
}
