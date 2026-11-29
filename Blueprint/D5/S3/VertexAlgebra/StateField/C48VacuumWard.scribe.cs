using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48VacuumWardDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48VacuumWard.";

    private static DocumentBlock Result(string id, string selector, string title, string statement) =>
        Describe.Lean(DescribeId.Create("c48-vacuum-ward-" + id), DeclarationHandle.Create(Source + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vacuum Ward pairings at central charge 48",
        H("Vacuum Ward pairings at central charge 48"),
        Blocks(
            Paragraph(Text("Write L_r for the conformal state's mode at index r+1. A vacuum word applies creation modes to the vacuum, with list entries recording the negatives of their indices. A positive word applies the modes in the order listed.")),
            Result("positive-iterate", "positiveWord_on_primary_iterate", "Commuting a positive word through a primary iterate",
                "Assume the primary commutator on the iterate and that positive Virasoro modes kill its right-hand state b. Applying a list of positive modes to a_j b shifts j by the sum of the indices and multiplies by the product of the successive commutator coefficients. Each step at current index j contributes (r+1)(h−1)−j for a state a of weight parameter h and updates j to r+j."),
            Result("projection-top", "projected_vacuum_pairing_of_top", "Projected vacuum pairing from the top mode",
                "For homogeneous a and b of weights h and k, assume the positive-mode primary commutator L_r(a_j b) − a_j(L_r b) = ((r+1)(h−1)−j) a_(r+j) b and L_r b = 0 for every r > 0 and every j. Let the linear map fix the vacuum and commute with the positive modes. If grade zero is the normalized vacuum line and the form is symmetric, the projected vacuum pairing is the prescribed top scalar B(a_(h+k−1) b, 1) times the coefficient from the positive word. The list has positive indices and their sum plus the starting mode index is h+k−1."),
            Result("projection-adjoint", "projected_vacuum_pairing", "The signed odd-primary top pairing",
                "The projected pairing assumes the same grading, form and linear map, with the positive-mode primary commutator L_r(a_j b) − a_j(L_r b) = ((r+1)(h−1)−j) a_(r+j) b and L_r b = 0 for every r > 0 and every j. Under the odd-primary adjoint for a, the top scalar is the negative of the pairing of b with a_(h−k−1) applied to the vacuum."),
            Result("gram", "vacuumGram_eq_pairing", "The vacuum Gram recurrence",
                "Assume B(1, 1) = 1, the vacuum adjoint identity B(1, L_(-r) x) = B(L_r 1, x), and the Virasoro commutator at central charge 48. The integer recurrence computes the vacuum matrix element B(1, positiveWord(P)(vacuumWord(Q))) for arbitrary acting list P and creating list Q with entries greater than one. Full Virasoro adjointness identifies this matrix element with B(vacuumWord(P), vacuumWord(Q)). Commuting a mode through the word gives the passed-mode, commutator and central terms. The empty acting list reads out the coefficient of the empty creating word."),
            Result("grade", "vacuumWord_mem_grade", "Homogeneity of a vacuum word",
                "If the conformal state has weight two and the vacuum has weight zero, the vacuum word belongs to the grade given by the sum of its list entries."))));
}
