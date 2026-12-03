using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumContext;

internal sealed class HossainTwoSquaresDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumContext/HossainTwoSquares.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/hossain2026outerplanarity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two squares sharing a vertex have quantum maximum one plus three times the square root of three, attained on two qubits.",
        H("The exact quantum value of two squares sharing a vertex"),
        Blocks(
            Def("Observable", "Edge observable",
                "An observable in a ring with star is fixed by star and squares to the identity. For bounded operators on a complex Hilbert space, star is the Hilbert-space adjoint."),
            Def("Square", "One square of observables",
                "The four edges in cyclic order are a, b, c, d. Each adjacent pair commutes, including a and d at the shared vertex."),
            Def("Realization", "Realization of H8",
                "Proposition S11(c) labels the squares by 0-1-2-3-0 and 0-4-5-6-0. Their edge sequences are a, b, c, d and p, q, r, s. The four cross-square commutations between a or d and p or s complete the pairwise commutations at vertex zero."),
            Def("context", "Seven context products",
                "In vertex order the products are (ad)(ps), ab, bc, cd, pq, qr, rs. All factors within each context commute."),
            Def("OddSigning", "Odd context signing",
                "Each of the seven real signs is either one or minus one and their product is minus one."),
            Def("quantumScore", "Signed state expectation",
                "Sum the seven signed real parts of the state evaluations of the corresponding context products."),
            Def("quantumScores", "Admissible quantum scores",
                "For each Lean universe u, take all realizations by bounded operators on any complete complex Hilbert space in that universe, all complex linear states taking the identity to one and taking a nonnegative real part on each T-adjoint times T, and all odd signings."),
            Describe.Lean(
                DescribeId.Create("hossain-h8-exact-quantum-value"),
                DeclarationHandle.Create(Prefix + "result"),
                H("An attained quantum maximum"),
                StatementSource.FromAuthor(Disp(new Formula.FunctionCall(
                    FormulaIdentifier.Create("IsGreatest"),
                    [F.Id("quantumScores"), Seq(D(1), Sp, Plus, Sp, D(3), Sqrt, Grp(D(3)))]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In every universe the stated endpoint belongs to quantumScores and bounds every element of that set. This determines the supremum in Section S6 for the H8 arrangement named in Proposition S11(c). The general question in Section S6 concerns all outerplanar arrangements without an even Hamiltonian cycle.")),
                    Paragraph(Text("Rescale the edges by signs so the only negative context is the shared vertex. For either square, set t = sqrt(3), X = a + c - tb and Y = 2c - a - td. Expanding 2X squared plus Y squared gives 18I - 4t(ab + bc + cd) + 2t ad. The two terms involving ac and ca cancel separately, using only the incident commutations. For the commuting central involutions A = ad and B = ps, the joint projections P++ and P-- give P++ + 3P-- = I - (A+B)/2 + AB. Combining these three nonnegative contributions bounds the score.")),
                    Paragraph(Text("For attainment, put the six Pauli directions at angles k pi/6 in the order a, b, c, d, q, r, alternating the qubit and using the normalized Bell vector. Repeat d at p and a at s. The unsigned expectations in vertex order are one, five copies of sqrt(3)/2, and minus sqrt(3)/2. The only negative sign is at vertex six. The orthonormal-coordinate matrix-to-operator equivalence preserves the products and adjoints, and the induced vector state gives the same expectations."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hossain-2026-two-squares-quantum-value"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Def(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("hossain-h8-" + name.Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);
}
