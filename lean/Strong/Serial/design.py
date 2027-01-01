"""The two single-diagonal controllers and the numbers that their drawings fix.

Both use one memory line, two loader lanes and the same physical modules.
serial_routes.py compares every count below with the routed circuit."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Design:
    title: str
    folder: str     # directory of the Lean modules that belong to this controller
    registers: int
    gates: int
    forks: int      # with the clock
    links: int
    crossings: tuple[int, int]  # links of the reply and of the write that cross the memory
    probe: int      # wire numbers of the output pins
    halt: int
    write: int
    loader: str     # Lean module and namespace of the two input lanes
    cuts: str       # Lean module that checks the contacts at the memory
    lanes: int = 2
    banks: int = 1

    @property
    def stations(self):
        """Every device with the clock, which is a fork, and the detector."""
        return self.registers + self.gates + self.forks + 1

    @property
    def spans(self):
        return self.links + len(self.crossings)

    @property
    def first_pin(self):
        """Wires 0 and 1 are constant. The pins are enable, load and reply."""
        return 2 + self.registers

    @property
    def reply(self):
        return self.first_pin + 2

    @property
    def first_fork(self):
        """Stations are numbered clock, detector, registers, gates, forks."""
        return 2 + self.registers + self.gates

    @property
    def loader_row(self):
        """In units of 2^132. The topmost link runs 50 units below the loader."""
        return -300 - 5*self.links - 50


DOUBLING = Design(title="serial", folder="Serial", registers=27, gates=314, forks=315,
                  links=974, crossings=(190, 973), probe=42, halt=85, write=345,
                  loader="SerialLoader", cuts="SerialCuts")
ZONE = Design(title="zone", folder="Zone", registers=50, gates=729, forks=730,
              links=2242, crossings=(442, 2240), probe=783, halt=415, write=782,
              loader="ZoneLoader", cuts="ZoneCuts")
