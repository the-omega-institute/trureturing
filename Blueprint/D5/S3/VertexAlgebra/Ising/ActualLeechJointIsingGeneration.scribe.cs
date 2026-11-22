using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Ising;

internal sealed class ActualLeechJointIsingGenerationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite joint highest-weight generation of the actual odd Leech sector.",
        H("Joint Generation for the Actual Leech Ising Frame"),
        Blocks(
            Paragraph(Text("In the actual rank-24 Leech lattice, take the 24 orthogonal norm-four charges of "),
                Ref("D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechNormFourFrame.charge"),
                Text(" and both signs of the axis state from "),
                Ref("D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis"),
                Text(". The index p lies in (Fin 12 × Bool) × Bool, with its final Boolean choosing the sign.")),
            Entry("leech-joint-generation-sector", "OddSector", "Actual odd Leech sector",
                "Use the negative parity submodule of the actual Leech twisted tensor carrier.",
                DescribeRole.Definition),
            Entry("leech-joint-generation-mode", "oddAxisMode", "Odd frame modes",
                "For the charge and sign at p, the mode L(p,n) is coefficient n + 1 of the actual "
                + "fixed source on the odd sector.", DescribeRole.Definition),
            Entry("leech-joint-generation-grade", "oddGrade", "Unshifted energy grade",
                "Take the eigenspace of the original total tensor energy at the integer d, "
                + "restricted to the odd sector.", DescribeRole.Definition),
            Entry("leech-joint-generation-axis-count", "card_axes", "Number of axes",
                "There are 48 signed axis indices."),
            Entry("leech-joint-generation-odd-restriction", "axisMode_on_odd", "Restriction of actual axis modes",
                "For every p, integer n and odd state x, the full orbifold axis mode takes (0,x) to (0,L(p,n)x)."),
            Entry("leech-joint-generation-commute", "oddAxisMode_commute", "Distinct axes commute",
                "For p ≠ q and all integer m and n, L(p,m) commutes with L(q,n)."),
            Entry("leech-joint-generation-virasoro", "oddAxisMode_virasoro", "Virasoro relation on the odd sector",
                "For every p and integers m and n, the commutator is (m − n)L(p,m + n) plus "
                + "(m³ − m)/24 times the identity when m + n = 0."),
            Entry("leech-joint-generation-energy-sum", "oddAxis_totalL0", "Sum of the zero modes",
                "For every odd state, the sum of the 48 zero modes agrees on its underlying twisted vector "
                + "with the original tensor L(0)."),
            Entry("leech-joint-generation-energy-shift", "oddAxisMode_mem_grade", "Energy shift",
                "For every axis and integers n and e, L(p,n) sends odd grade e into odd grade e − n."),
            Entry("leech-joint-generation-cubic", "oddAxis_cubic", "Ising cubic for each axis",
                "Each odd frame action satisfies the Ising cubic on its highest weights."),
            Entry("leech-joint-generation-highest-weight-grade", "jointHighestWeight_mem_grade",
                "Grade of a joint highest-weight vector",
                "A joint highest-weight vector with weights h(p) lies in an odd grade d ≥ 0, "
                + "with d an integer equal to the sum of its 48 weights."),
            Entry("leech-joint-generation-grade-bounds", "jointHighestWeight_degree_bounds", "Bounds in a known grade",
                "If a joint highest-weight vector lies in the integer odd grade d, then 2 ≤ d ≤ 24."),
            Entry("leech-joint-generation-bounded", "jointHighestWeight_bounded", "Bounded integral energy",
                "Every joint highest-weight vector lies in an integer odd grade d with 2 ≤ d ≤ 24, "
                + "and the sum of its 48 axis weights is d."),
            Describe.Lean(DescribeId.Create("leech-joint-generation-finite-generators"),
                DeclarationHandle.Create(Prefix + "exists_finite_jointHighestWeight_generators"),
                H("Finite joint highest-weight generators"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite set of odd Leech vectors generates the entire odd sector "
                    + "under strictly negative Virasoro modes of the 48 signed frame axes. Each generator "
                    + "lies in an integer total-energy grade 2 ≤ d ≤ 24 and is a joint highest-weight vector "
                    + "with each axis weight in {0, 1/2, 1/16}. Apply "),
                    Ref("D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan"),
                    Text(" to the actual odd modes and total-energy grades."))), DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
